// build: the toolchain, built beside the pinned upstream libraries. elan's defaults are left as they are.
//
// the model, the session and the language are checked by the upstream lean, and every theorem the lock asks for has to report
// its axioms. the editor is made from the exact FileWorker source that lean 4.35.0 ships. then the c is compiled and linked
// into one program, glean, which stands in a toolchain of its own under .build/toolchain. the machine inside it is made of the page of
// qbit and the bank of pbit, held here byte for byte at their commits, and of its own cursor, which is a glean program printed here.
//
// incremental and parallel build:
// - each lean module, glean_machine.inc, c object and final link carries a fail-closed content-hash stamp under .build/stamps/.
// - on any stamp hit, all declared output files are re-hashed to catch tampering, and every axiom-checked lean log is re-validated.
// - independent lean modules execute concurrently in DAG order up to GLEAN_BUILD_JOBS (default min(12, nproc)).
// - all c units compile in parallel up to GLEAN_BUILD_JOBS using ccache automatically unless USE_CCACHE=0.
#include "tool.h"

static char *root, *build, *lib, *c, *stamps, *lean, *lean_version, *lock_sha;
static List allowed, seen;
static int build_trace;

static void trace_log(const char *f, ...) {
    if (!build_trace) return;
    va_list a; va_start(a, f);
    fputs("[build] ", stderr);
    vfprintf(stderr, f, a);
    fputc('\n', stderr);
    fflush(stderr);
    va_end(a);
}
static void must(char *const argv[]) {
    Ran r = run(argv, (How){0});
    fputs(r.out, stdout); fputs(r.err, stderr); fflush(NULL);
    if (r.code) die("%s came back with %d", argv[0], r.code);
}
static List words_of(const J *j) { List l = {0}; if (is(j, J_ARR)) for (size_t i = 0; i < j->len; i++) if (str(j->v[i])) push(&l, j->v[i]->s); return l; }
static char *dotted(const char *name) { return replaced(name, "/", "."); }

static void copy_if_diff(const char *src, const char *dst) {
    if (is_file(dst) && !is_link(dst) && size_of(src) == size_of(dst)) {
        char *a = sha_file(src), *b = sha_file(dst);
        int same = a && b && !strcmp(a, b);
        free(a); free(b);
        if (same) return;
    }
    if (is_link(dst)) unlink(dst);
    copy_file(src, dst);
}

static char *stamp_get(const char *text, const char *key) {
    if (!text) return NULL;
    size_t klen = strlen(key);
    for (const char *p = text; *p; ) {
        size_t n = strcspn(p, "\r\n");
        if (n > klen && !strncmp(p, key, klen) && p[klen] == '=') return keep(p + klen + 1, n - klen - 1);
        p += n;
        if (p[0] == '\r' && p[1] == '\n') p += 2; else if (*p) p++;
    }
    return NULL;
}

static int verify_file_sha(const char *path, const char *expected, char **out_sha) {
    if (!expected || strlen(expected) != 64) return 0;
    char *got = sha_file(path);
    if (!got) return 0;
    if (strcmp(got, expected)) { free(got); return 0; }
    if (out_sha) *out_sha = got; else free(got);
    return 1;
}

// the names that reported their axioms in a log. a proof left open or an axiom the lock does not allow stops the build
static void reports(const char *log) {
    if (strstr(log, "sorryAx")) die("unfinished proof");
    for (const char *p = log; (p = strstr(p, "depends on axioms:")); ) {
        p += 18; while (isspace((unsigned char)*p)) p++;
        if (*p != '[') continue;
        const char *close = strchr(p, ']'); if (!close) continue;
        char *list = keep(p + 1, (size_t)(close - p - 1));
        for (char *t = strtok(copy_of(list), ","); t; t = strtok(NULL, ",")) { char *x = strip(t); if (*x && !has(&allowed, x)) die("%s", list); }
    }
    List l = lines(log);
    for (size_t i = 0; i < l.n; i++) {
        const char *s = l.v[i], *q; if (s[0] != '\'' || !(q = strchr(s + 1, '\'')) || q == s + 1) continue;
        const char *rest = q + 1; if (!isspace((unsigned char)*rest)) continue;
        while (isspace((unsigned char)*rest)) rest++;
        if (!starts(rest, "depends on axioms") && !starts(rest, "does not depend on any axioms")) continue;
        char *name = keep(s + 1, (size_t)(q - s - 1)); if (!has(&seen, name)) push(&seen, name);
    }
}

// the editor: lean's own FileWorker, with the session bank put where its snapshots are made and reported
static char *body;
static void once(const char *a, const char *b) {
    if (count(body, a) != 1) die("incompatible worker source: %s", a);
    body = replaced(body, a, b);
}
static void worker(const char *prefix, const char *to) {
    char *shell = slurp(say("%s/src/lean/Lean/Shell.lean", prefix), NULL);
    body = slurp(say("%s/src/lean/Lean/Server/FileWorker.lean", prefix), NULL);
    if (!body || !shell) die("the source of lean is not under %s", prefix);
    once("module\n\nprelude", "import Lean\nimport history");
    body = replaced(replaced(body, "public import ", "import "), "public section", "");
    once("namespace Lean.Server.FileWorker", "namespace Lean.Server.FileWorker.GleanWorker");
    once("end Lean.Server.FileWorker", "end Lean.Server.FileWorker.GleanWorker");
    char *start = strstr(body, "  register_builtin_option server.reportDelayMs"), *end = start ? strstr(start, "  /--") : NULL;
    if (!end) die("incompatible worker source: server.reportDelayMs");
    body = say("%.*s%s", (int)(start - body), body, end);
    once("server.reportDelayMs.get ctx.cmdlineOpts", "ctx.cmdlineOpts.get `server.reportDelayMs (if (← ctx.gleanBank.get).2.isSome then 0 else 200)");
    once("  processor                :", "  gleanBank : Glean.Editor.Ready\n  processor                :");
    once("    let processor ← Language.mkIncrementalProcessor processor",
         "    let gleanBank ← IO.mkRef (({} : Glean.Editor.History), none)\n"
         "    let traceHits := (← IO.getEnv \"GLEAN_TRACE\") == some \"1\"\n"
         "    let processor ← Glean.Editor.processor gleanBank processor traceHits");
    once("      processor\n      clientHasWidgets", "      processor\n      gleanBank\n      clientHasWidgets");
    once("      -- callback at the end of reporting",
         "      unless st.hasFatal do\n"
         "        Glean.Editor.complete ctx.gleanBank doc.initSnap\n"
         "      -- callback at the end of reporting");
    char *from = strstr(shell, "def setConfigOption "), *till = from ? strstr(from, "/--\nProcess a command-line option") : NULL;
    if (!till) die("incompatible worker source: setConfigOption");
    Buf b = {0};
    addf(&b, "%s\nnamespace Glean.Editor\nopen Lean\n%.*s\n", body, (int)(till - from), from);
    add(&b, "def run (args : List String) : IO UInt32 := do\n"
            "  let mut opts := ({} : Options)\n"
            "  for arg in args do\n"
            "    if let some flag := arg.dropPrefix? \"-D\" then\n"
            "      opts ← setConfigOption opts flag.copy\n"
            "  unsafe enableInitializersExecution\n"
            "  Lean.Server.FileWorker.GleanWorker.workerMain opts\n"
            "\n"
            "end Glean.Editor\n");
    size_t old_n = 0;
    char *old = slurp(to, &old_n);
    if (!old || old_n != b.n || memcmp(old, b.s, b.n) != 0) spit_atomic(to, b.s, b.n);
    free(old);
}

// ---------------------------------------------------------------- Lean DAG + content-hash stamps

typedef struct {
    char *from;
    char *name;
    char *stem;
    char *src_path;
    char *olean_path;
    char *c_path;
    char *log_path;
    char *stamp_path;
    char *err_path;
    int check_reports;
    int deps[32];
    int ndep;
    int pending_deps;
    int state;   // 0=waiting, 1=running, 2=done, 3=failed
    int hit;
#ifdef _WIN32
    HANDLE thr;
    int exit_code;
#else
    pid_t pid;
#endif
    char *in_sha;
    char *olean_sha;
} LeanMod;

static LeanMod mods[64];
static int nmods = 0;

static int add_lean_mod(const char *from, const char *name, int check_reports) {
    if (nmods >= 64) die("too many lean modules");
    LeanMod *m = &mods[nmods];
    memset(m, 0, sizeof *m);
    m->from = copy_of(from);
    m->name = copy_of(name);
    m->stem = dotted(name);
    m->src_path = say("%s/%s.lean", from, name);
    m->olean_path = say("%s/%s.olean", lib, name);
    m->c_path = say("%s/%s.c", c, m->stem);
    m->log_path = say("%s/%s.log", build, m->stem);
    m->stamp_path = say("%s/%s.stamp", stamps, m->stem);
    m->err_path = say("%s/.err.%s.%ld", stamps, m->stem, (long)getpid());
    m->check_reports = check_reports;
    return nmods++;
}

static int find_mod_by_stem(const char *stem) {
    for (int i = 0; i < nmods; i++) if (!strcmp(mods[i].stem, stem)) return i;
    return -1;
}

static const char *skip_lean_ws_comments(const char *p) {
    for (;;) {
        while (*p && isspace((unsigned char)*p)) p++;
        if (p[0] == '-' && p[1] == '-') {
            while (*p && *p != '\n') p++;
            continue;
        }
        if (p[0] == '/' && p[1] == '-') {
            int depth = 1; p += 2;
            while (*p && depth > 0) {
                if (p[0] == '/' && p[1] == '-') { depth++; p += 2; }
                else if (p[0] == '-' && p[1] == '/') { depth--; p += 2; }
                else p++;
            }
            continue;
        }
        break;
    }
    return p;
}

static int is_mod_char(unsigned char ch) {
    return isalnum(ch) || ch == '_' || ch == '.' || ch == '\'';
}

static void parse_lean_deps(int idx) {
    LeanMod *m = &mods[idx];
    char *src = slurp(m->src_path, NULL);
    if (!src) die("%s cannot be read", m->src_path);
    const char *p = src;
    for (;;) {
        p = skip_lean_ws_comments(p);
        if (!*p) break;
        const char *t0 = p;
        while (*p && is_mod_char((unsigned char)*p)) p++;
        if (p == t0) break;
        char *tok = keep(t0, (size_t)(p - t0));
        if (!strcmp(tok, "module") || !strcmp(tok, "prelude") || !strcmp(tok, "public") || !strcmp(tok, "private") || !strcmp(tok, "meta") || !strcmp(tok, "all")) {
            free(tok);
            continue;
        }
        if (!strcmp(tok, "import")) {
            free(tok);
            for (;;) {
                p = skip_lean_ws_comments(p);
                const char *m0 = p;
                while (*p && is_mod_char((unsigned char)*p)) p++;
                if (p == m0) break;
                char *mtok = keep(m0, (size_t)(p - m0));
                if (!strcmp(mtok, "all") || !strcmp(mtok, "meta") || !strcmp(mtok, "public") || !strcmp(mtok, "private")) {
                    free(mtok);
                    continue;
                }
                int dep = find_mod_by_stem(mtok);
                if (dep >= 0 && dep != idx) {
                    int dup = 0;
                    for (int k = 0; k < m->ndep; k++) if (m->deps[k] == dep) dup = 1;
                    if (!dup) {
                        if (m->ndep >= 32) die("too many imports in %s", m->name);
                        m->deps[m->ndep++] = dep;
                    }
                }
                free(mtok);
                break;
            }
            continue;
        }
        free(tok);
        break;
    }
    free(src);
    // sort deps by stem for deterministic signature
    for (int a = 0; a < m->ndep; a++) {
        for (int b = a + 1; b < m->ndep; b++) {
            if (strcmp(mods[m->deps[a]].stem, mods[m->deps[b]].stem) > 0) {
                int tmp = m->deps[a]; m->deps[a] = m->deps[b]; m->deps[b] = tmp;
            }
        }
    }
    m->pending_deps = m->ndep;
}

static void compute_lean_in_sha(LeanMod *m) {
    char *src_sha = sha_file(m->src_path);
    if (!src_sha) die("%s cannot be read", m->src_path);
    Buf sig = {0};
    addf(&sig, "lean-mod-v1\n%s\n%s\n%s\n%s\n%s\n", lean_version, lock_sha, m->from, m->name, src_sha);
    for (int k = 0; k < m->ndep; k++) {
        LeanMod *d = &mods[m->deps[k]];
        addf(&sig, "dep:%s=%s:%s\n", d->stem, d->in_sha, d->olean_sha);
    }
    m->in_sha = sha_of(sig.s, sig.n);
    free(src_sha);
    free(sig.s);
}

static int try_lean_stamp_hit(LeanMod *m) {
    char *st = slurp(m->stamp_path, NULL);
    if (!st) return 0;
    char *schema = stamp_get(st, "schema");
    char *in = stamp_get(st, "in");
    char *olean = stamp_get(st, "olean");
    char *csum = stamp_get(st, "c");
    char *logsum = stamp_get(st, "log");
    char *verified_olean = NULL;
    int ok = schema && !strcmp(schema, "lean-mod-v1")
          && in && !strcmp(in, m->in_sha)
          && verify_file_sha(m->olean_path, olean, &verified_olean)
          && verify_file_sha(m->c_path, csum, NULL)
          && verify_file_sha(m->log_path, logsum, NULL);
    free(schema); free(in); free(olean); free(csum); free(logsum); free(st);
    if (!ok) { free(verified_olean); return 0; }
    m->olean_sha = verified_olean;
    m->hit = 1;
    return 1;
}

static void write_lean_stamp(LeanMod *m) {
    char *olean_sha = sha_file(m->olean_path);
    char *c_sha = sha_file(m->c_path);
    char *log_sha = sha_file(m->log_path);
    if (!olean_sha || !c_sha || !log_sha) die("missing build output for %s", m->name);
    char *text = say("schema=lean-mod-v1\nin=%s\nolean=%s\nc=%s\nlog=%s\n", m->in_sha, olean_sha, c_sha, log_sha);
    spit_atomic(m->stamp_path, text, strlen(text));
    free(text); free(c_sha); free(log_sha);
    m->olean_sha = olean_sha;
}

static void mark_lean_done(int idx) {
    mods[idx].state = 2;
    for (int j = 0; j < nmods; j++) {
        if (mods[j].state != 0) continue;
        for (int k = 0; k < mods[j].ndep; k++) {
            if (mods[j].deps[k] == idx) mods[j].pending_deps--;
        }
    }
}

#ifdef _WIN32
static DWORD WINAPI win_lean_worker(LPVOID vp) {
    LeanMod *m = (LeanMod *)vp;
    Ran r = run(ARGV(lean, "-DwarningAsError=true", "-R", m->from, "-c", m->c_path, "-o", m->olean_path, m->src_path), (How){0});
    spit(m->log_path, r.out, r.out_n);
    spit(m->err_path, r.err, r.err_n);
    m->exit_code = r.code;
    return 0;
}
#endif

static void run_lean_dag(int jobs) {
    for (int i = 0; i < nmods; i++) parse_lean_deps(i);
    int done = 0, active = 0, first_failed = -1;
    while (done < nmods) {
        int progressed = 0;
        if (first_failed < 0) {
            for (int i = 0; i < nmods; i++) {
                LeanMod *m = &mods[i];
                if (m->state != 0 || m->pending_deps != 0) continue;
                if (!m->in_sha) compute_lean_in_sha(m);
                if (try_lean_stamp_hit(m)) {
                    trace_log("lean-hit %s", m->stem);
                    mark_lean_done(i);
                    done++;
                    progressed = 1;
                    continue;
                }
                if (active >= jobs) continue;
                unlink(m->stamp_path);
                unlink(m->err_path);
                char *dir = copy_of(m->olean_path), *slash = strrchr(dir, '/');
                if (slash) { *slash = 0; mkdirs(dir); }
                free(dir);
                trace_log("lean-compile %s", m->stem);
                fflush(NULL);
#ifdef _WIN32
                m->exit_code = 1;
                m->thr = CreateThread(NULL, 0, win_lean_worker, m, 0, NULL);
                if (!m->thr) die("CreateThread failed (%lu)", (unsigned long)GetLastError());
#else
                pid_t pid = fork();
                if (pid < 0) die("fork: %s", strerror(errno));
                if (!pid) {
                    Ran r = run(ARGV(lean, "-DwarningAsError=true", "-R", m->from, "-c", m->c_path, "-o", m->olean_path, m->src_path), (How){0});
                    spit(m->log_path, r.out, r.out_n);
                    spit(m->err_path, r.err, r.err_n);
                    _exit(r.code ? (r.code < 126 ? r.code : 1) : 0);
                }
                m->pid = pid;
#endif
                m->state = 1;
                active++;
                progressed = 1;
            }
        }
        if (progressed && active < jobs && first_failed < 0) {
            // Check if more modules became ready immediately from stamp hits
            int ready_more = 0;
            for (int i = 0; i < nmods; i++) if (mods[i].state == 0 && mods[i].pending_deps == 0) { ready_more = 1; break; }
            if (ready_more) continue;
        }
        if (active == 0) {
            if (first_failed >= 0) break;
            if (done < nmods) die("cyclic lean import dependency");
            break;
        }
        int idx = -1, code = 1;
#ifdef _WIN32
        HANDLE hs[64];
        int hmap[64];
        DWORD nh = 0;
        for (int i = 0; i < nmods; i++) if (mods[i].state == 1) { hs[nh] = mods[i].thr; hmap[nh] = i; nh++; }
        DWORD wr = WaitForMultipleObjects(nh, hs, FALSE, INFINITE);
        if (wr >= WAIT_OBJECT_0 + nh) die("WaitForMultipleObjects failed");
        idx = hmap[wr - WAIT_OBJECT_0];
        CloseHandle(mods[idx].thr);
        mods[idx].thr = NULL;
        code = mods[idx].exit_code;
#else
        int st = 0;
        pid_t w = waitpid(-1, &st, 0);
        if (w < 0) { if (errno == EINTR) continue; die("waitpid: %s", strerror(errno)); }
        for (int i = 0; i < nmods; i++) if (mods[i].state == 1 && mods[i].pid == w) { idx = i; break; }
        if (idx < 0) continue;
        code = WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st);
#endif
        active--;
        LeanMod *m = &mods[idx];
        char *err = slurp(m->err_path, NULL);
        if (err && *err) { fputs(err, stderr); fflush(stderr); }
        free(err);
        unlink(m->err_path);
        if (code != 0) {
            m->state = 3;
            if (first_failed < 0) first_failed = idx;
        } else {
            write_lean_stamp(m);
            mark_lean_done(idx);
            done++;
        }
    }
    if (first_failed >= 0) {
        LeanMod *m = &mods[first_failed];
        char *log = slurp(m->log_path, NULL);
        die("%s", (log && *log) ? log : say("failed to compile %s", m->name));
    }
}

// ---------------------------------------------------------------- Parallel C compilation + object stamps

typedef struct {
    char *name;
    char *obj_path;
    char *stamp_path;
    char *out_path;
    char *err_path;
    List argv;      // canonical compiler argv (without ccache)
    List deps;      // source file + local headers
    char *in_sha;
    char *obj_sha;
    int hit;
    int state;      // 0=waiting, 1=running, 2=done, 3=failed
#ifdef _WIN32
    HANDLE thr;
    int exit_code;
    List run_cmd;
#else
    pid_t pid;
#endif
} CJob;

static CJob cjobs[32];
static int ncjobs = 0;

static CJob *add_cjob(const char *name, char *const argv[], char *const deps[]) {
    if (ncjobs >= 32) die("too many c jobs");
    CJob *j = &cjobs[ncjobs++];
    memset(j, 0, sizeof *j);
    j->name = copy_of(name);
    j->obj_path = at_path(build, name);
    j->stamp_path = say("%s/obj_%s.stamp", stamps, name);
    j->out_path = say("%s/.cout.%s.%ld", stamps, name, (long)getpid());
    j->err_path = say("%s/.cerr.%s.%ld", stamps, name, (long)getpid());
    for (int i = 0; argv[i]; i++) push(&j->argv, copy_of(argv[i]));
    for (int i = 0; deps[i]; i++) push(&j->deps, copy_of(deps[i]));
    return j;
}

static void compute_cjob_in_sha(CJob *j) {
    Buf sig = {0};
    addf(&sig, "c-obj-v1\n%s\n", lean_version);
    for (size_t i = 0; i < j->argv.n; i++) addf(&sig, "arg:%s\n", j->argv.v[i]);
    for (size_t i = 0; i < j->deps.n; i++) {
        char *h = sha_file(j->deps.v[i]);
        if (!h) die("%s cannot be read", j->deps.v[i]);
        addf(&sig, "dep:%s=%s\n", j->deps.v[i], h);
        free(h);
    }
    j->in_sha = sha_of(sig.s, sig.n);
    free(sig.s);
}

static int try_cjob_stamp_hit(CJob *j) {
    char *st = slurp(j->stamp_path, NULL);
    if (!st) return 0;
    char *schema = stamp_get(st, "schema");
    char *in = stamp_get(st, "in");
    char *obj = stamp_get(st, "obj");
    char *verified = NULL;
    int ok = schema && !strcmp(schema, "c-obj-v1")
          && in && !strcmp(in, j->in_sha)
          && verify_file_sha(j->obj_path, obj, &verified);
    free(schema); free(in); free(obj); free(st);
    if (!ok) { free(verified); return 0; }
    j->obj_sha = verified;
    j->hit = 1;
    return 1;
}

#ifdef _WIN32
static DWORD WINAPI win_cjob_worker(LPVOID vp) {
    CJob *j = (CJob *)vp;
    Ran r = run(j->run_cmd.v, (How){0});
    spit(j->out_path, r.out, r.out_n);
    spit(j->err_path, r.err, r.err_n);
    j->exit_code = r.code;
    return 0;
}
#endif

static void run_cjobs_parallel(int jobs, const char *ccache_bin) {
    int todo = 0;
    for (int i = 0; i < ncjobs; i++) {
        CJob *j = &cjobs[i];
        compute_cjob_in_sha(j);
        if (try_cjob_stamp_hit(j)) {
            trace_log("cc-hit %s", j->name);
            j->state = 2;
        } else {
            todo++;
        }
    }
    if (!todo) return;
    int active = 0, next = 0, first_failed = -1;
    while (next < ncjobs || active > 0) {
        while (first_failed < 0 && active < jobs && next < ncjobs) {
            CJob *j = &cjobs[next++];
            if (j->state != 0) continue;
            unlink(j->stamp_path);
            unlink(j->out_path);
            unlink(j->err_path);
            trace_log("cc-compile %s%s", j->name, ccache_bin ? " (ccache)" : "");
            List cmd = {0};
            if (ccache_bin && j->argv.n > 0 && !strstr(j->argv.v[0], "ccache")) push(&cmd, (char *)ccache_bin);
            for (size_t k = 0; k < j->argv.n; k++) push(&cmd, j->argv.v[k]);
            push(&cmd, NULL);
            fflush(NULL);
#ifdef _WIN32
            j->run_cmd = cmd;
            j->exit_code = 1;
            j->thr = CreateThread(NULL, 0, win_cjob_worker, j, 0, NULL);
            if (!j->thr) die("CreateThread failed (%lu)", (unsigned long)GetLastError());
#else
            pid_t pid = fork();
            if (pid < 0) die("fork: %s", strerror(errno));
            if (!pid) {
                Ran r = run(cmd.v, (How){0});
                spit(j->out_path, r.out, r.out_n);
                spit(j->err_path, r.err, r.err_n);
                _exit(r.code ? (r.code < 126 ? r.code : 1) : 0);
            }
            free(cmd.v);
            j->pid = pid;
#endif
            j->state = 1;
            active++;
        }
        if (active == 0) break;
        int idx = -1, code = 1;
#ifdef _WIN32
        HANDLE hs[32];
        int hmap[32];
        DWORD nh = 0;
        for (int i = 0; i < ncjobs; i++) if (cjobs[i].state == 1) { hs[nh] = cjobs[i].thr; hmap[nh] = i; nh++; }
        DWORD wr = WaitForMultipleObjects(nh, hs, FALSE, INFINITE);
        if (wr >= WAIT_OBJECT_0 + nh) die("WaitForMultipleObjects failed");
        idx = hmap[wr - WAIT_OBJECT_0];
        CloseHandle(cjobs[idx].thr);
        cjobs[idx].thr = NULL;
        free(cjobs[idx].run_cmd.v);
        cjobs[idx].run_cmd = (List){0};
        code = cjobs[idx].exit_code;
#else
        int st = 0;
        pid_t w = waitpid(-1, &st, 0);
        if (w < 0) { if (errno == EINTR) continue; die("waitpid: %s", strerror(errno)); }
        for (int i = 0; i < ncjobs; i++) if (cjobs[i].state == 1 && cjobs[i].pid == w) { idx = i; break; }
        if (idx < 0) continue;
        code = WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st);
#endif
        active--;
        CJob *j = &cjobs[idx];
        char *out = slurp(j->out_path, NULL), *err = slurp(j->err_path, NULL);
        if (out && *out) { fputs(out, stdout); fflush(stdout); }
        if (err && *err) { fputs(err, stderr); fflush(stderr); }
        free(out); free(err);
        unlink(j->out_path); unlink(j->err_path);
        if (code != 0) {
            j->state = 3;
            if (first_failed < 0) first_failed = idx;
        } else {
            char *obj_sha = sha_file(j->obj_path);
            if (!obj_sha) die("missing object %s", j->obj_path);
            char *text = say("schema=c-obj-v1\nin=%s\nobj=%s\n", j->in_sha, obj_sha);
            spit_atomic(j->stamp_path, text, strlen(text));
            free(text);
            j->obj_sha = obj_sha;
            j->state = 2;
        }
    }
    if (first_failed >= 0) die("%s failed to compile", cjobs[first_failed].name);
}

int main(void) {
    root = real(".");
    build_trace = getenv("GLEAN_BUILD_TRACE") && !strcmp(getenv("GLEAN_BUILD_TRACE"), "1");
    int jobs = default_jobs("GLEAN_BUILD_JOBS", 12);
    char *text = slurp("architecture-lock.json", NULL); const char *why = "it is not here";
    const J *lock = text ? json(text, &why) : NULL; if (!lock) die("architecture-lock.json: %s. run this from the root of glean", why);
    lock_sha = sha_of(text, strlen(text));
    const J *spec = at(lock, "lean_spec"), *law = at(lock, "law"), *state = at(law, "state");
    if (!spec || !state) die("architecture-lock.json does not say lean_spec and law.state");
    const J *machine = at(law, "machine"), *hardware = at(machine, "hardware");
    if (!is(hardware, J_ARR) || !str(at(machine, "cursor"))) die("architecture-lock.json does not say law.machine");

    // fail-fast pin verification before launching any build workers
    char *held = sha_file(str(at(state, "file")));
    if (!held || strcmp(held, str(at(state, "sha256")))) die("%s is not the file of %s at %.7s", str(at(state, "file")), str(at(state, "from")), str(at(state, "commit")));
    for (size_t i = 0; i < hardware->len; i++) {
        const J *h = hardware->v[i]; char *is_ = sha_file(str(at(h, "file")));
        if (!is_ || strcmp(is_, str(at(h, "sha256")))) die("%s is not %s of %s at %.7s", str(at(h, "file")), str(at(h, "at")), str(at(h, "from")), str(at(h, "commit")));
    }

    build = at_path(root, ".build"); lib = at_path(build, "lean"); c = at_path(build, "c"); stamps = at_path(build, "stamps");
    char *out = at_path(build, "toolchain");
    mkdirs(lib); mkdirs(c); mkdirs(stamps); mkdirs(at_path(out, "bin"));
#ifdef _WIN32
    char *prefix = real(asked(ARGV("lean.exe", "--print-prefix"), NULL));
    if (!strcmp(prefix, real(out))) die("select the upstream toolchain to bootstrap glean");
    lean = at_path(prefix, "bin/lean.exe");
    char *leanc = is_file(at_path(prefix, "bin/leanc.exe")) ? at_path(prefix, "bin/leanc.exe") : at_path(prefix, "bin/leanc");
#else
    char *prefix = real(asked(ARGV("lean", "--print-prefix"), NULL));
    if (!strcmp(prefix, real(out))) die("select the upstream toolchain to bootstrap glean");
    lean = at_path(prefix, "bin/lean"); char *leanc = at_path(prefix, "bin/leanc");
#endif
    lean_version = asked(ARGV(lean, "--version"), NULL);
    if (!strstr(lean_version, "version 4.35.0,")) die("select leanprover/lean4:v4.35.0 for this checkout");
    tool_setenv("LEAN_PATH", lib);
    allowed = words_of(at(spec, "allowed_axioms"));

    // generate worker.lean up front (write-only-if-changed) so worker and glean participate in the unified Lean DAG
    worker(prefix, at_path(build, "worker.lean"));

    List files = words_of(at(spec, "required_files")); const char *proofs = str(at(spec, "root"));
    for (size_t i = 0; i < files.n; i++) {
        const char *name = strrchr(files.v[i], '/') ? strrchr(files.v[i], '/') + 1 : files.v[i], *dot = strrchr(name, '.');
        add_lean_mod(proofs, keep(name, dot ? (size_t)(dot - name) : strlen(name)), 1);
    }
    add_lean_mod("src", "history", 1);
    const char *parts[] = {"glean/step", "glean/opt", "qbit/state", "glean/protocol", "glean/speak"};
    int speak_idx = -1;
    for (int i = 0; i < 5; i++) {
        int idx = add_lean_mod("src", parts[i], 1);
        if (!strcmp(parts[i], "glean/speak")) speak_idx = idx;
    }
    add_lean_mod(build, "worker", 0);
    add_lean_mod("src", "glean", 0);

    // compile all lean modules in DAG order with fail-closed content-hash stamp caching
    run_lean_dag(jobs);

    // ALWAYS re-validate every theorem-bearing log (even on stamp cache hit!)
    for (int i = 0; i < nmods; i++) {
        if (!mods[i].check_reports) continue;
        char *log = slurp(mods[i].log_path, NULL);
        if (!log) die("missing log %s", mods[i].log_path);
        reports(log);
        free(log);
    }

    // the machine cursor: printed from its own glean program, cached with fail-closed content-hash stamp
    char *cursor_path = copy_of(str(at(machine, "cursor")));
    char *cursor = slurp(cursor_path, NULL); if (!cursor) die("%s is not here", cursor_path);
    char *spoken = say("%s\ndef main : IO Unit := glean.speak \"\" %s [%s.c]\n", cursor, str(at(machine, "world")), str(at(machine, "law")));
    char *spoken_sha = sha_of(spoken, strlen(spoken));
    Buf msig = {0};
    addf(&msig, "machine-inc-v1\n%s\n%s\n%s\n%s\n%s\n", lean_version, lock_sha, spoken_sha, mods[speak_idx].in_sha, mods[speak_idx].olean_sha);
    char *machine_in_sha = sha_of(msig.s, msig.n);
    free(msig.s); free(spoken_sha);
    char *machine_inc = at_path(build, "glean_machine.inc");
    char *machine_stamp = at_path(stamps, "glean_machine.inc.stamp");
    int machine_hit = 0;
    {
        char *st = slurp(machine_stamp, NULL);
        if (st) {
            char *schema = stamp_get(st, "schema");
            char *in = stamp_get(st, "in");
            char *out_sha = stamp_get(st, "out");
            if (schema && !strcmp(schema, "machine-inc-v1") && in && !strcmp(in, machine_in_sha) && verify_file_sha(machine_inc, out_sha, NULL)) {
                char *inc_text = slurp(machine_inc, NULL);
                if (inc_text && strstr(inc_text, "_back(")) machine_hit = 1;
                free(inc_text);
            }
            free(schema); free(in); free(out_sha); free(st);
        }
    }
    if (machine_hit) {
        trace_log("machine-hit glean_machine.inc");
    } else {
        unlink(machine_stamp);
        trace_log("machine-gen glean_machine.inc");
        spit_text(at_path(build, "program.setup.json"), "{\"name\": \"program\", \"isModule\": false, \"imports\": [{\"module\": \"glean.speak\", \"importAll\": false, \"isExported\": true, \"isMeta\": false}], "
                  "\"importArts\": {}, \"dynlibs\": [], \"plugins\": [], \"options\": {}}\n");
        Ran printed = run(ARGV(lean, "-DwarningAsError=true", say("--setup=%s", at_path(build, "program.setup.json")), "--stdin", "--run", cursor_path), (How){.input = spoken, .input_n = strlen(spoken)});
        if (printed.code || !strstr(printed.out, "_back(")) die("%s%s\nthe cursor of the machine was not printed", printed.out, printed.err);
        spit_atomic(machine_inc, printed.out, printed.out_n);
        char *out_sha = sha_of(printed.out, printed.out_n);
        char *st_text = say("schema=machine-inc-v1\nin=%s\nout=%s\n", machine_in_sha, out_sha);
        spit_atomic(machine_stamp, st_text, strlen(st_text));
        free(st_text); free(out_sha);
    }

    List required = words_of(at(spec, "required_theorems")), more = words_of(at(law, "required_theorems")), missing = {0};
    for (size_t i = 0; i < more.n; i++) push(&required, more.v[i]);
    for (size_t i = 0; i < required.n; i++) if (!has(&seen, required.v[i]) && !has(&missing, required.v[i])) push(&missing, required.v[i]);
    if (missing.n) { sort(&missing); die("missing axiom reports: %s", join(&missing, ", ")); }
    List symbols = words_of(at(lock, "mandatory_generated_symbols")); char *model = slurp(at_path(c, "model.c"), NULL);
    for (size_t i = 0; i < symbols.n; i++) if (!model || !strstr(model, symbols.v[i])) die("missing generated symbol: %s", symbols.v[i]);
    printf("%zu axiom reports checked\n", seen.n); fflush(stdout);

    const char *subs[] = {"include", "share", "src"};
    for (int i = 0; i < 3; i++) relink_if_needed(at_path(prefix, subs[i]), at_path(out, subs[i]));
    // the language stands in the toolchain's own library. a law needs nothing but its import
    if (is_link(at_path(out, "lib"))) unlink(at_path(out, "lib"));
    mkdirs(at_path(out, "lib/lean/glean")); mkdirs(at_path(out, "lib/lean/qbit"));
    List libs = listdir(at_path(prefix, "lib")), leans = listdir(at_path(prefix, "lib/lean")), bins = listdir(at_path(prefix, "bin"));
    for (size_t i = 0; i < libs.n; i++) if (strcmp(libs.v[i], "lean")) relink_if_needed(say("%s/lib/%s", prefix, libs.v[i]), say("%s/lib/%s", out, libs.v[i]));
    for (size_t i = 0; i < leans.n; i++) relink_if_needed(say("%s/lib/lean/%s", prefix, leans.v[i]), say("%s/lib/lean/%s", out, leans.v[i]));
    for (int i = 0; i < 5; i++) copy_if_diff(say("%s/%s.olean", lib, parts[i]), say("%s/lib/lean/%s.olean", out, parts[i]));
    // what the printed c of a whole program stands on: the nest, and the cursor of the machine
    mkdirs(at_path(out, "lib/glean")); copy_if_diff("src/glean/nest.h", at_path(out, "lib/glean/nest.h")); copy_if_diff(machine_inc, at_path(out, "lib/glean/glean_machine.inc"));
    for (size_t i = 0; i < bins.n; i++) {
        if (!strcmp(bins.v[i], "lean") || !strcmp(bins.v[i], "glean") ||
            !strcmp(bins.v[i], "lean.exe") || !strcmp(bins.v[i], "glean.exe")) continue;
        char *from = say("%s/bin/%s", prefix, bins.v[i]), *to = say("%s/bin/%s", out, bins.v[i]);
#ifdef _WIN32
        copy_if_diff(from, to);
#else
        if (strcmp(bins.v[i], "lake")) relink_if_needed(from, to); else copy_if_diff(from, to);
#endif
    }

#ifdef _WIN32
    char *cc = getenv("CC");
    if (!cc || !*cc) {
        char *lean_clang = at_path(prefix, "bin/clang.exe");
        cc = is_file(lean_clang) ? lean_clang : "clang";
    }
#else
    char *cc = getenv("CC") ? getenv("CC") : "cc";
#endif
    char *ccache_bin = find_ccache();

    // register all 14 c compilation units (7 core + prefix + 6 lean-generated units) for parallel stamped compilation
    add_cjob("glean.o",
             ARGV(leanc, "-O2", "-Dmain=glean_main", "-c", at_path(c, "glean.c"), "-o", at_path(build, "glean.o")),
             ARGV(at_path(c, "glean.c")));
    add_cjob("main.o",
             ARGV(cc, "-O2", "-c", "src/main.c", "-o", at_path(build, "main.o")),
             ARGV("src/main.c"));
    add_cjob("laws.o",
             ARGV(cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Dmain=glean_laws", "-c", "tools/law.c", "-o", at_path(build, "laws.o")),
             ARGV("tools/law.c", "tools/tool.h"));
    add_cjob("graph.o",
             ARGV(cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Dmain=glean_graph", "-c", "tools/graph.c", "-o", at_path(build, "graph.o")),
             ARGV("tools/graph.c", "tools/tool.h"));
#if defined(__x86_64__) || defined(_M_X64)
    add_cjob("machine.o",
             ARGV(cc, "-std=c11", "-O3", "-mno-fma", "-Wall", "-Wextra", "-Werror", "-Isrc", say("-I%s", build), "-c", "src/machine.c", "-o", at_path(build, "machine.o")),
             ARGV("src/machine.c", "tools/tool.h", "src/glean/nest.h", "src/qbit/boundary.h", "src/pbit/pbit_window.h", "src/pbit/pbit_core.h", machine_inc));
#else
    add_cjob("machine.o",
             ARGV(cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Isrc", say("-I%s", build), "-c", "src/machine.c", "-o", at_path(build, "machine.o")),
             ARGV("src/machine.c", "tools/tool.h", "src/glean/nest.h", "src/qbit/boundary.h", "src/pbit/pbit_window.h", "src/pbit/pbit_core.h", machine_inc));
#endif
    add_cjob("boundary.o",
             ARGV(cc, "-O2", "-c", "src/qbit/boundary.c", "-o", at_path(build, "boundary.o")),
             ARGV("src/qbit/boundary.c", "src/qbit/boundary.h"));
    add_cjob("pbit_core.o",
             ARGV(cc, "-O2", "-c", "src/pbit/pbit_core.c", "-o", at_path(build, "pbit_core.o")),
             ARGV("src/pbit/pbit_core.c", "src/pbit/pbit_core.h"));
    add_cjob("prefix.o",
             ARGV(leanc, "-O2", "-c", "src/prefix.c", "-o", at_path(build, "prefix.o")),
             ARGV("src/prefix.c"));
    const char *units[] = {"worker", "history", "model", "cavity_core", "jolt_spec", "intent_header"};
    for (int i = 0; i < 6; i++) {
        char *obj = say("%s.o", units[i]);
        char *src_c = say("%s/%s.c", c, units[i]);
        add_cjob(obj, ARGV(leanc, "-O2", "-c", src_c, "-o", at_path(build, obj)), ARGV(src_c));
    }

    run_cjobs_parallel(jobs, ccache_bin);

#ifdef _WIN32
    char *glean_bin = at_path(out, "bin/glean.exe");
#else
    char *glean_bin = at_path(out, "bin/glean");
#endif
    List link = {0};
    push(&link, leanc); push(&link, "-O2"); push(&link, at_path(build, "prefix.o")); push(&link, at_path(build, "main.o")); push(&link, at_path(build, "glean.o")); push(&link, at_path(build, "laws.o")); push(&link, at_path(build, "graph.o"));
    push(&link, at_path(build, "machine.o")); push(&link, at_path(build, "boundary.o")); push(&link, at_path(build, "pbit_core.o"));
    for (int i = 0; i < 6; i++) push(&link, say("%s/%s.o", build, units[i]));
    push(&link, "-leanshared");
#if defined(_WIN32)
    push(&link, "-lleanshared"); push(&link, "-lleanshared_1"); push(&link, "-lleanshared_2"); push(&link, "-lInit_shared");
    push(&link, "-o"); push(&link, glean_bin); push(&link, NULL);
#elif defined(__APPLE__)
    push(&link, say("-Wl,-rpath,%s/../lib", "@executable_path")); push(&link, say("-Wl,-rpath,%s/../lib/lean", "@executable_path")); push(&link, "-o"); push(&link, glean_bin); push(&link, NULL);
#else
    push(&link, "-Wl,--no-as-needed"); push(&link, "-lleanshared"); push(&link, "-lleanshared_1"); push(&link, "-lleanshared_2"); push(&link, "-lInit_shared");
    push(&link, say("-Wl,-rpath,%s/../lib", "$ORIGIN")); push(&link, say("-Wl,-rpath,%s/../lib/lean", "$ORIGIN")); push(&link, "-o"); push(&link, glean_bin); push(&link, NULL);
#endif

    Buf lsig = {0};
    addf(&lsig, "link-glean-v1\n%s\n", lean_version);
    for (size_t i = 0; i + 1 < link.n; i++) addf(&lsig, "arg:%s\n", link.v[i]);
    for (int i = 0; i < ncjobs; i++) addf(&lsig, "obj:%s=%s\n", cjobs[i].name, cjobs[i].obj_sha);
    char *link_in_sha = sha_of(lsig.s, lsig.n);
    free(lsig.s);
    char *link_stamp = at_path(stamps, "link_glean.stamp");
    int link_hit = 0;
    {
        char *st = slurp(link_stamp, NULL);
        if (st) {
            char *schema = stamp_get(st, "schema");
            char *in = stamp_get(st, "in");
            char *bin = stamp_get(st, "bin");
            if (schema && !strcmp(schema, "link-glean-v1") && in && !strcmp(in, link_in_sha) && verify_file_sha(glean_bin, bin, NULL)) link_hit = 1;
            free(schema); free(in); free(bin); free(st);
        }
    }
    if (link_hit) {
        trace_log("link-hit glean");
    } else {
        unlink(link_stamp);
        trace_log("link glean");
        must(link.v);
        char *bin_sha = sha_file(glean_bin);
        if (!bin_sha) die("missing linked binary %s", glean_bin);
        char *st_text = say("schema=link-glean-v1\nin=%s\nbin=%s\n", link_in_sha, bin_sha);
        spit_atomic(link_stamp, st_text, strlen(st_text));
        free(st_text); free(bin_sha);
    }
#ifdef _WIN32
    copy_if_diff(glean_bin, at_path(out, "bin/lean.exe"));
#else
    relink_if_needed("glean", at_path(out, "bin/lean"));
#endif
    must(ARGV(glean_bin, "--glean-version"));
    return 0;
}
