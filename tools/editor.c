// editor LEAN GLEAN [FILE]: a real editor session held against the upstream server and then against glean's. the same edits, the same
// diagnostics, and glean restores a branch it has already checked.
#include "tool.h"

#ifdef _WIN32
typedef struct { HANDLE proc; HANDLE in; HANDLE out; } Server;

static Server start(const char *binary, const char *cwd, const char *log) {
    SECURITY_ATTRIBUTES sa = { sizeof(SECURITY_ATTRIBUTES), NULL, TRUE };
    HANDLE to_r = NULL, to_w = NULL, from_r = NULL, from_w = NULL;
    if (!CreatePipe(&to_r, &to_w, &sa, 0) || !CreatePipe(&from_r, &from_w, &sa, 0)) {
        die("editor: CreatePipe failed (%lu)", (unsigned long)GetLastError());
    }
    SetHandleInformation(to_w, HANDLE_FLAG_INHERIT, 0);
    SetHandleInformation(from_r, HANDLE_FLAG_INHERIT, 0);
    HANDLE err_h = CreateFileA(log, GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, &sa,
                               CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (err_h == INVALID_HANDLE_VALUE) die("editor: cannot open %s", log);
    const char *env_mods[] = { "GLEAN_TRACE=1", "LEAN_SYSROOT", "LEAN_WORKER_PATH", "LEAN_PATH", NULL };
    How eh = {0}; eh.env = env_mods;
    char *env_block = win_build_env_block(eh);
    Buf cmd = {0}; put(&cmd, "", 0);
    win_quote_arg(&cmd, binary);
    add(&cmd, " --server -Dserver.reportDelayMs=0");
    STARTUPINFOA si;
    memset(&si, 0, sizeof si);
    si.cb = sizeof si;
    si.dwFlags = STARTF_USESTDHANDLES;
    si.hStdInput = to_r;
    si.hStdOutput = from_w;
    si.hStdError = err_h;
    PROCESS_INFORMATION pi;
    memset(&pi, 0, sizeof pi);
    fflush(NULL);
    BOOL ok = CreateProcessA(NULL, cmd.s, NULL, NULL, TRUE, 0, env_block, cwd, &si, &pi);
    DWORD err = ok ? 0 : GetLastError();
    free(cmd.s); free(env_block);
    CloseHandle(to_r); CloseHandle(from_w); CloseHandle(err_h);
    if (!ok) {
        CloseHandle(to_w); CloseHandle(from_r);
        die("editor: CreateProcessA failed for %s (%lu)", binary, (unsigned long)err);
    }
    CloseHandle(pi.hThread);
    return (Server){ pi.hProcess, to_w, from_r };
}
static void send_msg(Server *s, const char *body) {
    char *all = say("Content-Length: %zu\r\n\r\n%s", strlen(body), body); size_t n = strlen(all), sent = 0;
    while (sent < n) {
        DWORD wrote = 0;
        DWORD chunk = (n - sent) > 65536u ? 65536u : (DWORD)(n - sent);
        if (!WriteFile(s->in, all + sent, chunk, &wrote, NULL) || wrote == 0) die("editor: the server closed its input");
        sent += (size_t)wrote;
    }
    free(all);
}
static const J *receive(Server *s) {
    Buf head = {0}; put(&head, "", 0); char c = 0;
    while (head.n < 4 || memcmp(head.s + head.n - 4, "\r\n\r\n", 4)) {
        DWORD got = 0;
        if (!ReadFile(s->out, &c, 1, &got, NULL) || got == 0) die("editor: the language server closed its output");
        put(&head, &c, 1);
    }
    size_t length = 0; List l = lines(head.s);
    for (size_t i = 0; i < l.n; i++) if (!strncasecmp(l.v[i], "content-length:", 15)) length = (size_t)strtoul(l.v[i] + 15, NULL, 10);
    char *body = need(length + 1); size_t got_tot = 0;
    while (got_tot < length) {
        DWORD got = 0;
        DWORD chunk = (length - got_tot) > 65536u ? 65536u : (DWORD)(length - got_tot);
        if (!ReadFile(s->out, body + got_tot, chunk, &got, NULL) || got == 0) die("editor: the language server closed its output");
        got_tot += (size_t)got;
    }
    const char *why; const J *j = json(body, &why); if (!j) die("editor: the server said something that is not json: %s", why);
    return j;
}
static void stop_server(Server *s) {
    CloseHandle(s->in);
    WaitForSingleObject(s->proc, 120000u);
    CloseHandle(s->proc);
    CloseHandle(s->out);
}
static char *file_uri(const char *path) {
    if (path[0] && path[1] == ':') return say("file:///%s", path);
    return say("file://%s", path);
}
static const char *tmp_root(void) {
    const char *t = getenv("TEMP");
    if (!t || !*t) t = getenv("TMP");
    return (t && *t) ? t : ".";
}
#else
typedef struct { pid_t pid; int in, out; } Server;

static void late(int s) { (void)s; const char m[] = "editor: the server did not answer in 120 s\n"; if (write(2, m, sizeof m - 1)) {} _exit(1); }
static Server start(const char *binary, const char *cwd, const char *log) {
    int to[2], from[2]; if (pipe(to) || pipe(from)) die("pipe: %s", strerror(errno));
    fflush(NULL);
    pid_t pid = fork(); if (pid < 0) die("fork: %s", strerror(errno));
    if (!pid) {
        if (chdir(cwd)) _exit(127);
        setsid(); setenv("GLEAN_TRACE", "1", 1); unsetenv("LEAN_SYSROOT"); unsetenv("LEAN_WORKER_PATH"); unsetenv("LEAN_PATH");
        int e = open(log, O_WRONLY | O_CREAT | O_TRUNC, 0644);
        dup2(to[0], 0); dup2(from[1], 1); dup2(e, 2); close(to[0]); close(to[1]); close(from[0]); close(from[1]); close(e);
        execl(binary, binary, "--server", "-Dserver.reportDelayMs=0", (char *)NULL); _exit(127);
    }
    close(to[0]); close(from[1]);
    return (Server){pid, to[1], from[0]};
}
static void send_msg(Server *s, const char *body) {
    char *all = say("Content-Length: %zu\r\n\r\n%s", strlen(body), body); size_t n = strlen(all), sent = 0;
    while (sent < n) { ssize_t k = write(s->in, all + sent, n - sent); if (k < 0) { if (errno == EINTR) continue; die("editor: the server closed its input"); } sent += (size_t)k; }
    free(all);
}
static const J *receive(Server *s) {
    Buf head = {0}; put(&head, "", 0); char c;
    while (head.n < 4 || memcmp(head.s + head.n - 4, "\r\n\r\n", 4)) { ssize_t k = read(s->out, &c, 1); if (k <= 0) { if (k < 0 && errno == EINTR) continue; die("editor: the language server closed its output"); } put(&head, &c, 1); }
    size_t length = 0; List l = lines(head.s);
    for (size_t i = 0; i < l.n; i++) if (!strncasecmp(l.v[i], "content-length:", 15)) length = (size_t)strtoul(l.v[i] + 15, NULL, 10);
    char *body = need(length + 1); size_t got = 0;
    while (got < length) { ssize_t k = read(s->out, body + got, length - got); if (k <= 0) { if (k < 0 && errno == EINTR) continue; die("editor: the language server closed its output"); } got += (size_t)k; }
    const char *why; const J *j = json(body, &why); if (!j) die("editor: the server said something that is not json: %s", why);
    return j;
}
static void stop_server(Server *s) {
    close(s->in); int st; while (waitpid(s->pid, &st, 0) < 0 && errno == EINTR) {}
    close(s->out);
}
static char *file_uri(const char *path) { return say("file://%s", path); }
static const char *tmp_root(void) { return getenv("TMPDIR") ? getenv("TMPDIR") : "/tmp"; }
#endif

// what the server says of one version of the document, up to its answer to the ticket: each diagnostic's severity, words and range
static char *until(Server *s, long long ticket, long long version, const char *uri, int *wrong) {
    char *said = NULL;
    for (;;) {
        const J *e = receive(s), *method = at(e, "method"), *id = at(e, "id");
        if (method && id) { Buf b = {0}; add(&b, "{\"jsonrpc\": \"2.0\", \"id\": "); json_out(&b, id); add(&b, ", \"result\": null}"); send_msg(s, b.s); }
        else if (is_whole(id) && id->i == ticket) { if (at(e, "error")) { Buf b = {0}; json_out(&b, e); die("editor: %s", b.s); } return said; }
        else if (str(method) && !strcmp(method->s, "textDocument/publishDiagnostics")) {
            const J *p = at(e, "params"), *v = at(p, "version"), *d = at(p, "diagnostics");
            if (!str(at(p, "uri")) || strcmp(at(p, "uri")->s, uri) || (v && v->k != J_NULL && !(is_whole(v) && v->i == version))) continue;
            Buf b = {0}; put(&b, "", 0); *wrong = 0;
            for (size_t i = 0; is(d, J_ARR) && i < d->len; i++) {
                const J *sev = at(d->v[i], "severity");
                json_out(&b, sev); add(&b, " "); json_out(&b, at(d->v[i], "message")); add(&b, " "); json_out(&b, at(d->v[i], "range")); add(&b, "\n");
                if (is_whole(sev) && sev->i == 1) *wrong = 1;
            }
            said = b.s;
        }
    }
}
#define VERSIONS 21
static int restores;
static void session(const char *binary, const char *cwd, char **versions, char **seen, int *wrong, double *ms) {
    const char *name = strrchr(binary, '/') ? strrchr(binary, '/') + 1 : binary;
    char *doc = at_path(cwd, "Branch.lean"), *uri = file_uri(doc), *log = say("%s/%s.log", cwd, name), *root = file_uri(cwd);
    spit_text(doc, versions[0]);
    Server s = start(binary, cwd, log); int unused;
    send_msg(&s, say("{\"jsonrpc\": \"2.0\", \"method\": \"initialize\", \"params\": {\"processId\": %d, \"rootUri\": \"%s\", \"capabilities\": {}}, \"id\": 0}", (int)getpid(), root));
    until(&s, 0, 0, uri, &unused);
    send_msg(&s, "{\"jsonrpc\": \"2.0\", \"method\": \"initialized\", \"params\": {}}");
    for (int v = 1; v <= VERSIONS; v++) {
        double began = now_ms(); Buf b = {0};
        if (v == 1) { addf(&b, "{\"jsonrpc\": \"2.0\", \"method\": \"textDocument/didOpen\", \"params\": {\"textDocument\": {\"uri\": \"%s\", \"version\": 1, \"languageId\": \"lean4\", \"text\": ", uri); json_string(&b, versions[0]); add(&b, "}}}"); }
        else { addf(&b, "{\"jsonrpc\": \"2.0\", \"method\": \"textDocument/didChange\", \"params\": {\"textDocument\": {\"uri\": \"%s\", \"version\": %d}, \"contentChanges\": [{\"text\": ", uri, v); json_string(&b, versions[v - 1]); add(&b, "}]}}"); }
        send_msg(&s, b.s);
        send_msg(&s, say("{\"jsonrpc\": \"2.0\", \"method\": \"textDocument/waitForDiagnostics\", \"params\": {\"uri\": \"%s\", \"version\": %d}, \"id\": %d}", uri, v, v));
        seen[v - 1] = until(&s, v, v, uri, &wrong[v - 1]);
        ms[v - 1] = now_ms() - began;
        if (!seen[v - 1]) die("editor: no versioned diagnostics at edit %d", v);
    }
    send_msg(&s, say("{\"jsonrpc\": \"2.0\", \"method\": \"textDocument/didClose\", \"params\": {\"textDocument\": {\"uri\": \"%s\"}}}", uri));
    send_msg(&s, say("{\"jsonrpc\": \"2.0\", \"method\": \"shutdown\", \"params\": {}, \"id\": %d}", VERSIONS + 1));
    until(&s, VERSIONS + 1, 0, uri, &unused);
    send_msg(&s, "{\"jsonrpc\": \"2.0\", \"method\": \"exit\"}");
    stop_server(&s);
    char *said = slurp(log, NULL); restores = said ? (int)count(said, "glean editor restore") : 0;
    printf("%s ms [", name); for (int i = 0; i < VERSIONS; i++) printf("%s%.2f", i ? ", " : "", ms[i]);
    printf("] restores %d\n", restores); fflush(stdout);
}

int main(int argc, char **argv) {
    if (argc < 3) die("editor LEAN GLEAN [FILE]");
#ifndef _WIN32
    signal(SIGALRM, late); alarm(120);
#endif
    char *lean = real(argv[1]), *glean = real(argv[2]), *dir = tempdir(tmp_root());
    Buf body = {0}; put(&body, "", 0);
    if (argc > 3) { char *given = slurp(argv[3], NULL); if (!given) die("editor: %s cannot be read", argv[3]); add(&body, starts(given, "import Std\n") ? given + 11 : given); }
    else for (int i = 0; i < 128; i++) addf(&body, "theorem t%d (n : Nat) : n + 0 = n := by simp\n", i);
    char *good = say("import Std\nexample : 1 = 1 := rfl\n%s", body.s), *at_ = strstr(good, "1 = 1");
    char *bad = say("%.*s1 = 2%s", (int)(at_ - good), good, at_ + 5), *fresh = say("%s\nexample : 2 = 2 := rfl\n", good);
    char *versions[VERSIONS]; int v = 0;
    for (int i = 0; i < 4; i++) { versions[v++] = good; versions[v++] = bad; }
    versions[v++] = fresh; versions[v++] = good;
    for (int i = 0; i < 9; i++) versions[v++] = say("%s\n-- %d\n", good, i);
    versions[v++] = bad; versions[v++] = good;
    char *ref[VERSIONS], *got[VERSIONS]; int ref_wrong[VERSIONS], got_wrong[VERSIONS]; double a[VERSIONS], b[VERSIONS];
    session(lean, dir, versions, ref, ref_wrong, a);
    session(glean, dir, versions, got, got_wrong, b);
    for (int k = 0; k < VERSIONS; k++) {
        if (strcmp(ref[k], got[k])) die("editor: diagnostics mismatch %d: %.200s vs %.200s", k + 1, ref[k], got[k]);
        if (ref_wrong[k] != !strcmp(versions[k], bad)) die("editor: unexpected compiler verdict %d: %.200s", k + 1, ref[k]);
    }
    if (restores != 7) die("editor: expected 7 restores, observed %d", restores);
    double ma = median(a + 2, 6), mb = median(b + 2, 6);
    printf("matching diagnostics %d alternating edit median ms [%.3f, %.3f] ratio %.2f\n", VERSIONS, ma, mb, ma / mb);
    rmtree(dir);
    return 0;
}
