// law FOLDER [NAME...]: every program in the folder, through the phases in their order.
//
//     model      the laws themselves, written once and forward
//     proof      each loses nothing, checked by the kernel, and `returns` stands for it
//     retire     no host is written in c and no way back is written by hand: a journey is written in glean
//     machine    its journeys gone on by the machine inside glean, out and back on the page and the bank
//     native1-3  the same journeys by the c that glean prints of the whole program, at -O3, at -O0 and with every number
//                the theorem asks for looked at
//     positive   the machine and the three stand on one line: as many instructions, the same roots seen, and all of them returned
//     witness    not one of the numbers was wrong, and the machine was asked for as many as the c
//
// a file whose name begins with refused holds laws that would lose something, laws that step out of a closed world, worlds
// that are not what they say and journeys that can not be gone on. each has to be refused where it stands, in the words above
// it. a closed world also gives its seal, and the seal has to say that nothing in it was written anywhere else. names after
// the folder choose the files.
#include "tool.h"

static int bad, good;
static const char *SEAL_KEYS[] = {"glean", "world", "closed", "bytes", "registers", "lent", "fns", "laws", "foreign", NULL};

static void told(int ok, const char *what) {
    bad += !ok; good += !!ok;
    size_t wide = points(what);
    printf("%s%*s%s\n", what, wide < 91 ? (int)(92 - wide) : 1, "", ok ? "pass" : "FAIL"); fflush(stdout);
}
static int blank(const char *s) { while (*s) if (!isspace((unsigned char)*s++)) return 0; return 1; }
static int flag(const J *j, int k) { return j && j->k == k; }
static long long digits(const char *s) { s += strcspn(s, "0123456789"); return *s ? strtoll(s, NULL, 10) : -1; }
// how many numbers a run says it was asked for, where it says none of them was wrong. -1 where it does not say so
static long long asked_of(const char *text) {
    const char *at = strstr(text, " numbers were asked for and 0 of them were wrong");
    if (!at) return -1;
    const char *from = at; while (from > text && isdigit((unsigned char)from[-1])) from--;
    return from < at ? strtoll(from, NULL, 10) : -1;
}

static const J *parse_seal(Ran p, char **why) {
    if (p.code || blank(p.out)) { char *all = strip(say("%s%s", p.out, p.err)); *why = *all ? all : say("exit %d with empty seal", p.code); return NULL; }
    const char *reason; const J *j = json(p.out, &reason);
    if (!j) { *why = say("invalid seal json: %s", reason); return NULL; }
    if (!is(j, J_OBJ)) { *why = "seal report is not a json object"; return NULL; }
    List missing = {0}; for (const char **k = SEAL_KEYS; *k; k++) if (!at(j, *k)) push(&missing, (char *)*k);
    if (missing.n) { sort(&missing); *why = say("incomplete seal report, missing %s", join(&missing, ", ")); return NULL; }
    const J *laws = at(j, "laws");
    if (!str(at(j, "world")) || !*at(j, "world")->s || !(flag(at(j, "closed"), J_TRUE) || flag(at(j, "closed"), J_FALSE)) || !is(at(j, "registers"), J_ARR) || !is(at(j, "lent"), J_ARR)
        || !is(at(j, "fns"), J_ARR) || !is(laws, J_ARR) || !is(at(j, "foreign"), J_ARR) || !laws->len) { *why = "incomplete or malformed seal fields"; return NULL; }
    for (size_t i = 0; i < laws->len; i++) if (!str(at(laws->v[i], "name")) || !*at(laws->v[i], "name")->s) { *why = "malformed law entry in seal report"; return NULL; }
    return j;
}

// the seal of a law, or nothing and the reason
static const J *seal_of(const char *glean, const char *law, char **why) {
    Ran p = run(ARGV((char *)glean, "--seal", (char *)law), (How){0});
    return parse_seal(p, why);
}

// ---------------------------------------------------------------- async subprocess capture for inner parallelism

#ifndef _WIN32
typedef struct {
    pid_t pid;
    char *path;
    Ran r;
    double secs;
} AsyncCmd;

static void write_ran_file(const char *path, Ran r, double secs) {
    FILE *f = fopen(path, "wb");
    if (!f) _exit(126);
    int code = r.code;
    size_t on = r.out_n, en = r.err_n;
    if (fwrite(&code, sizeof code, 1, f) != 1 || fwrite(&secs, sizeof secs, 1, f) != 1
        || fwrite(&on, sizeof on, 1, f) != 1 || fwrite(&en, sizeof en, 1, f) != 1
        || (on && fwrite(r.out, 1, on, f) != on)
        || (en && fwrite(r.err, 1, en, f) != en)
        || fclose(f)) _exit(126);
}

static int read_ran_file(const char *path, Ran *r, double *secs) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    int code = 1; double s = 0; size_t on = 0, en = 0;
    int ok = fread(&code, sizeof code, 1, f) == 1 && fread(&s, sizeof s, 1, f) == 1
          && fread(&on, sizeof on, 1, f) == 1 && fread(&en, sizeof en, 1, f) == 1;
    char *ob = ok ? need(on + 1) : NULL;
    char *eb = ok ? need(en + 1) : NULL;
    if (ok && on && fread(ob, 1, on, f) != on) ok = 0;
    if (ok && en && fread(eb, 1, en, f) != en) ok = 0;
    fclose(f);
    if (!ok) { free(ob); free(eb); return 0; }
    r->code = code; r->out = ob; r->out_n = on; r->err = eb; r->err_n = en;
    if (secs) *secs = s;
    return 1;
}

static AsyncCmd start_cmd(const char *out_dir, const char *tag, char *const argv[]) {
    AsyncCmd a = {0};
    a.path = say("%s/.sub_%ld_%s.bin", out_dir, (long)getpid(), tag);
    unlink(a.path);
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) die("fork: %s", strerror(errno));
    if (!pid) {
        double t0 = now_ms();
        Ran r = run(argv, (How){0});
        double secs = (now_ms() - t0) / 1000.0;
        write_ran_file(a.path, r, secs);
        _exit(0);
    }
    a.pid = pid;
    return a;
}

static void finish_cmd(AsyncCmd *a) {
    if (a->pid <= 0) return;
    int st = 0;
    while (waitpid(a->pid, &st, 0) < 0 && errno == EINTR) {}
    a->pid = 0;
    if (!WIFEXITED(st) || WEXITSTATUS(st) != 0 || !read_ran_file(a->path, &a->r, &a->secs)) {
        a->r = (Ran){1, copy_of(""), 0, copy_of("subtask failed\n"), 15};
        a->secs = 0.0;
    }
    unlink(a->path);
}
#endif

typedef struct {
    const char *folder;
    const char *out;
    const char *glean;
    const char *cc;
    const char *beside;
    const Re *nested;
    const Re *closed;
    const Re *goes;
} LawCtx;

typedef struct {
    int compiled;
    Ran made;
    Ran ran;
} BuildRes;

#ifndef _WIN32
static void check_seal_result(const char *stem, int says_nested, int says_closed, Ran seal_ran) {
    char *why; const J *seal = parse_seal(seal_ran, &why);
    if (!seal) { told(0, say("%s: seal failed (%s)", stem, head(why, 80))); return; }
    const J *registers = at(seal, "registers"); int is_closed = flag(at(seal, "closed"), J_TRUE), none_foreign = !at(seal, "foreign")->len;
    if (says_nested) {
        const J *nest = at(seal, "nest"); long long size = 0; size_t held = 0, reached = 0; int direct = 1;
        for (size_t i = 0; i < registers->len; i++) {
            const J *r = registers->v[i], *laid = at(r, "laid"); const char *name = str(at(r, "name")), *type = str(at(r, "type")); int of_nest = 0;
            for (size_t k = 0; name && is(nest, J_ARR) && k < nest->len; k++) of_nest |= str(nest->v[k]) && !strcmp(nest->v[k]->s, name);
            long long bits = type ? digits(type) : -1;
            if (of_nest) { reached++; direct &= is(laid, J_ARR) && !laid->len && bits >= 0; }
            else {
                held++;
                int one = is(laid, J_ARR) && laid->len == 1 && str(laid->v[0]) && (!strcmp(laid->v[0]->s, "1") || !strcmp(laid->v[0]->s, "2"));
                direct &= one && bits >= 0;
                if (one && bits >= 0) size += bits / 8 * (laid->v[0]->s[0] - '0');
            }
        }
        if (!direct || !held) size = 0;
        const J *bytes = at(seal, "cursor_bytes");
        told(is_closed && flag(at(seal, "nested"), J_TRUE) && none_foreign && size > 0 && size <= 4096 && is_whole(bytes) && bytes->i == size,
             reached ? say("%s: nested cursor, %lld bytes, and %zu registers of the nest that it reaches", stem, size, reached) : say("%s: nested cursor, %lld bytes", stem, size));
    }
    if (says_closed || is_closed)
        told(is_closed && none_foreign && registers->len > 0 && at(seal, "laws")->len > 0, say("%s: closed, %zu registers, %zu laws, nothing in it that glean did not print", stem, registers->len, at(seal, "laws")->len));
}
#endif

static void check_one_law(const LawCtx *ctx, const char *fname, int parallel_inner, int *programs, int *home) {
    char *stem = keep(fname, strlen(fname) - 6), *law = at_path(ctx->folder, fname);
    if (starts(fname, "refused")) {
        char *source = slurp(law, NULL); List text = lines(source ? source : ""); size_t dues = 0;
        Ran p = run(ARGV((char *)ctx->glean, "--json", law), (How){0});
        for (size_t n = 2; n <= text.n; n++) if ((starts(text.v[n - 1], "law ") || starts(text.v[n - 1], "world ") || starts(text.v[n - 1], "journey ")) && starts(text.v[n - 2], "-- ")) dues++;
        if (!dues) { told(0, say("%s: refused file declares no expected error lines", stem)); return; }
        if (!p.code) { told(0, say("%s: refused file exited 0 unexpectedly", stem)); return; }
        List rows = lines(p.out), said = {0}; const char *wrong = NULL; size_t read = 0;
        long long *where = need(sizeof *where * (rows.n + 1));
        for (size_t i = 0; i < rows.n && !wrong; i++) {
            if (blank(rows.v[i])) continue;
            const char *reason; const J *r = json(rows.v[i], &reason);
            if (!r) { wrong = say("incomplete diagnostic json (%s)", reason); break; }
            read++;
            if (!is(r, J_OBJ) || !at(r, "severity") || !str(at(r, "severity")) || strcmp(at(r, "severity")->s, "error")) continue;
            const J *pos = at(r, "pos");
            if (!is(pos, J_OBJ) || !at(pos, "line") || !at(r, "data")) { wrong = "error row missing pos.line or data"; break; }
            size_t k = 0; for (; k < said.n; k++) if (where[k] == at(pos, "line")->i) break;
            char *data = str(at(r, "data")) ? at(r, "data")->s : "";
            if (k < said.n) said.v[k] = data; else { where[said.n] = at(pos, "line")->i; push(&said, data); }
        }
        if (!wrong && !read) wrong = "incomplete diagnostic json (empty output)";
        if (wrong) { told(0, say("%s: %s", stem, wrong)); return; }
        for (size_t n = 2; n <= text.n; n++) if ((starts(text.v[n - 1], "law ") || starts(text.v[n - 1], "world ") || starts(text.v[n - 1], "journey ")) && starts(text.v[n - 2], "-- ")) {
            const char *words = text.v[n - 2] + 3, *got = "", *second = text.v[n - 1] + strcspn(text.v[n - 1], " (");
            for (size_t k = 0; k < said.n; k++) if (where[k] == (long long)n) got = said.v[k];
            if (*second) second++;
            told(strstr(got, words) != NULL, say("%s %s: %s", stem, keep(second, strcspn(second, " (")), words));
        }
        told(said.n == dues, "and nothing else is said");
        return;
    }

    if (!parallel_inner) {
        double t = now_ms();
        Ran p = run(ARGV((char *)ctx->glean, "--law", law), (How){0});
        t = (now_ms() - t) / 1000;
        int printed = !p.code && !blank(p.out);
        told(printed, say("%s: it loses nothing, checked and printed in %.2f s", stem, t));
        if (!printed) { printf("%s%s\n", p.out, p.err); return; }
        spit(say("%s/%s.inc", ctx->out, stem), p.out, p.out_n);
        char *source = slurp(law, NULL), *host = say("%s/%s.c", ctx->folder, stem);
        int says_nested = matches(ctx->nested, source), says_closed = matches(ctx->closed, source);
        told(!is_file(host), say("%s: no host in c, and no way back written by hand", stem));
        if (matches(ctx->goes, source)) {
            (*programs)++;
            t = now_ms();
            Ran m = run(ARGV((char *)ctx->glean, "--run", law), (How){0});
            t = (now_ms() - t) / 1000;
            List said = lines(strip(m.out)); int back = !m.code && said.n >= 2 && starts(said.v[said.n - 1], "the machine: ");
            for (size_t i = 0; i + 1 < said.n; i++) back &= ends(said.v[i], ", returned");
            told(back, say("%s: %zu %s out and back on the page and the bank in %.2f s", stem, said.n ? said.n - 1 : 0, said.n == 2 ? "journey" : "journeys", t));
            if (!back) { printf("%s%s\n", m.out, m.err); return; }
            Buf went = {0}; for (size_t i = 0; i + 1 < said.n; i++) { if (i) add(&went, "\n"); add(&went, said.v[i]); }
            Ran w = run(ARGV((char *)ctx->glean, "--whole", law), (How){0});
            if (w.code || blank(w.out)) { told(0, say("%s: it was not said whole in c", stem)); printf("%s%s\n", w.out, w.err); return; }
            char *whole = say("%s/%s.c", ctx->out, stem); spit(whole, w.out, w.out_n);
            const char *build[3] = {"o3", "o0", "true"}; int same = 1; long long asked = -1;
            for (int k = 0; k < 3 && same; k++) {
#ifdef _WIN32
                char *exe = say("%s/%s-%s.exe", ctx->out, stem, build[k]);
#else
                char *exe = say("%s/%s-%s", ctx->out, stem, build[k]);
#endif
                Ran made = k == 2 ? run(ARGV((char *)ctx->cc, "-O2", "-DGLEAN_TRUE", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-sign-compare", "-I", (char *)ctx->beside, whole, "-o", exe, "-lm"), (How){0})
                                  : run(ARGV((char *)ctx->cc, k ? "-O0" : "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-sign-compare", "-I", (char *)ctx->beside, whole, "-o", exe, "-lm"), (How){0});
                if (made.code) { told(0, say("%s: %s failed to compile", stem, build[k])); printf("%s%s\n", made.out, made.err); same = 0; break; }
                Ran r = run(ARGV(exe), (How){0});
                if (r.code || strcmp(strip(r.out), went.s)) { told(0, say("%s: %s does not say what the machine says", stem, build[k])); printf("the machine:\n%s\n%s:\n%s%s\n", went.s, build[k], r.out, r.err); same = 0; }
                if (k == 2) asked = asked_of(r.err);
            }
            if (!same) return;
            told(1, say("%s: %s%s, the machine and the printed c on three builds", stem, said.v[0], said.n > 2 ? say(" and %zu more", said.n - 2) : ""));
            told(asked >= 0 && asked == asked_of(said.v[said.n - 1]), say("%s: %lld numbers were asked for and 0 of them were wrong, by the machine and by the printed c", stem, asked));
            (*home)++;
        }
        char *why; const J *seal = seal_of(ctx->glean, law, &why);
        if (!seal) { told(0, say("%s: seal failed (%s)", stem, head(why, 80))); return; }
        Ran fake = {0}; (void)fake;
        const J *registers = at(seal, "registers"); int is_closed = flag(at(seal, "closed"), J_TRUE), none_foreign = !at(seal, "foreign")->len;
        if (says_nested) {
            const J *nest = at(seal, "nest"); long long size = 0; size_t held = 0, reached = 0; int direct = 1;
            for (size_t i = 0; i < registers->len; i++) {
                const J *r = registers->v[i], *laid = at(r, "laid"); const char *name = str(at(r, "name")), *type = str(at(r, "type")); int of_nest = 0;
                for (size_t k = 0; name && is(nest, J_ARR) && k < nest->len; k++) of_nest |= str(nest->v[k]) && !strcmp(nest->v[k]->s, name);
                long long bits = type ? digits(type) : -1;
                if (of_nest) { reached++; direct &= is(laid, J_ARR) && !laid->len && bits >= 0; }
                else {
                    held++;
                    int one = is(laid, J_ARR) && laid->len == 1 && str(laid->v[0]) && (!strcmp(laid->v[0]->s, "1") || !strcmp(laid->v[0]->s, "2"));
                    direct &= one && bits >= 0;
                    if (one && bits >= 0) size += bits / 8 * (laid->v[0]->s[0] - '0');
                }
            }
            if (!direct || !held) size = 0;
            const J *bytes = at(seal, "cursor_bytes");
            told(is_closed && flag(at(seal, "nested"), J_TRUE) && none_foreign && size > 0 && size <= 4096 && is_whole(bytes) && bytes->i == size,
                 reached ? say("%s: nested cursor, %lld bytes, and %zu registers of the nest that it reaches", stem, size, reached) : say("%s: nested cursor, %lld bytes", stem, size));
        }
        if (says_closed || is_closed)
            told(is_closed && none_foreign && registers->len > 0 && at(seal, "laws")->len > 0, say("%s: closed, %zu registers, %zu laws, nothing in it that glean did not print", stem, registers->len, at(seal, "laws")->len));
        return;
    }

#ifdef _WIN32
    (void)parallel_inner;
#else
    // parallel inner phases: overlap --law, --run, --whole -> (o3 || o0 || true), and --seal
    char *source = slurp(law, NULL), *host = say("%s/%s.c", ctx->folder, stem);
    int says_nested = source && matches(ctx->nested, source);
    int says_closed = source && matches(ctx->closed, source);
    int has_journey = source && matches(ctx->goes, source);

    AsyncCmd a_law = start_cmd(ctx->out, "law", ARGV((char *)ctx->glean, "--law", law));
    AsyncCmd a_seal = start_cmd(ctx->out, "seal", ARGV((char *)ctx->glean, "--seal", law));
    AsyncCmd a_run = {0}, a_whole = {0};
    if (has_journey) {
        a_run = start_cmd(ctx->out, "run", ARGV((char *)ctx->glean, "--run", law));
        a_whole = start_cmd(ctx->out, "whole", ARGV((char *)ctx->glean, "--whole", law));
    }

    // Start the three native C builds+runs as soon as --whole returns, while --run and --seal are still running
    BuildRes bres[3];
    memset(bres, 0, sizeof bres);
    int whole_ready = 0;
    const char *build[3] = {"o3", "o0", "true"};
    if (has_journey) {
        finish_cmd(&a_whole);
        if (!a_whole.r.code && !blank(a_whole.r.out)) {
            char *whole = say("%s/%s.c", ctx->out, stem);
            spit(whole, a_whole.r.out, a_whole.r.out_n);
            whole_ready = 1;
            pid_t bpids[3] = {0, 0, 0};
            char *mp[3], *rp[3];
            for (int k = 0; k < 3; k++) {
                mp[k] = say("%s/.sub_%ld_m%d.bin", ctx->out, (long)getpid(), k);
                rp[k] = say("%s/.sub_%ld_r%d.bin", ctx->out, (long)getpid(), k);
                unlink(mp[k]); unlink(rp[k]);
                fflush(NULL);
                pid_t pid = fork();
                if (pid < 0) die("fork: %s", strerror(errno));
                if (!pid) {
    #ifdef _WIN32
                char *exe = say("%s/%s-%s.exe", ctx->out, stem, build[k]);
#else
                char *exe = say("%s/%s-%s", ctx->out, stem, build[k]);
#endif
                    Ran made = k == 2 ? run(ARGV((char *)ctx->cc, "-O2", "-DGLEAN_TRUE", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-sign-compare", "-I", (char *)ctx->beside, whole, "-o", exe, "-lm"), (How){0})
                                      : run(ARGV((char *)ctx->cc, k ? "-O0" : "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-sign-compare", "-I", (char *)ctx->beside, whole, "-o", exe, "-lm"), (How){0});
                    write_ran_file(mp[k], made, 0.0);
                    if (!made.code) {
                        Ran r = run(ARGV(exe), (How){0});
                        write_ran_file(rp[k], r, 0.0);
                    }
                    _exit(0);
                }
                bpids[k] = pid;
            }
            for (int k = 0; k < 3; k++) {
                int st = 0; while (waitpid(bpids[k], &st, 0) < 0 && errno == EINTR) {}
                if (read_ran_file(mp[k], &bres[k].made, NULL)) {
                    bres[k].compiled = !bres[k].made.code;
                    if (bres[k].compiled) {
                        if (!read_ran_file(rp[k], &bres[k].ran, NULL)) bres[k].ran = (Ran){1, copy_of(""), 0, copy_of("run failed\n"), 11};
                    }
                } else {
                    bres[k].made = (Ran){1, copy_of(""), 0, copy_of("compile worker failed\n"), 22};
                }
                unlink(mp[k]); unlink(rp[k]);
            }
        }
        finish_cmd(&a_run);
    }
    finish_cmd(&a_law);
    finish_cmd(&a_seal);

    // Emit checks in exact canonical serial order
    int printed = !a_law.r.code && !blank(a_law.r.out);
    told(printed, say("%s: it loses nothing, checked and printed in %.2f s", stem, a_law.secs));
    if (!printed) { printf("%s%s\n", a_law.r.out, a_law.r.err); return; }
    spit(say("%s/%s.inc", ctx->out, stem), a_law.r.out, a_law.r.out_n);
    told(!is_file(host), say("%s: no host in c, and no way back written by hand", stem));
    if (has_journey) {
        (*programs)++;
        List said = lines(strip(a_run.r.out)); int back = !a_run.r.code && said.n >= 2 && starts(said.v[said.n - 1], "the machine: ");
        for (size_t i = 0; i + 1 < said.n; i++) back &= ends(said.v[i], ", returned");
        told(back, say("%s: %zu %s out and back on the page and the bank in %.2f s", stem, said.n ? said.n - 1 : 0, said.n == 2 ? "journey" : "journeys", a_run.secs));
        if (!back) { printf("%s%s\n", a_run.r.out, a_run.r.err); return; }
        Buf went = {0}; for (size_t i = 0; i + 1 < said.n; i++) { if (i) add(&went, "\n"); add(&went, said.v[i]); }
        if (!whole_ready) { told(0, say("%s: it was not said whole in c", stem)); printf("%s%s\n", a_whole.r.out, a_whole.r.err); return; }
        int same = 1; long long asked = -1;
        for (int k = 0; k < 3 && same; k++) {
            if (!bres[k].compiled) { told(0, say("%s: %s failed to compile", stem, build[k])); printf("%s%s\n", bres[k].made.out, bres[k].made.err); same = 0; break; }
            Ran r = bres[k].ran;
            if (r.code || strcmp(strip(r.out), went.s)) { told(0, say("%s: %s does not say what the machine says", stem, build[k])); printf("the machine:\n%s\n%s:\n%s%s\n", went.s, build[k], r.out, r.err); same = 0; }
            if (k == 2) asked = asked_of(r.err);
        }
        if (!same) return;
        told(1, say("%s: %s%s, the machine and the printed c on three builds", stem, said.v[0], said.n > 2 ? say(" and %zu more", said.n - 2) : ""));
        told(asked >= 0 && asked == asked_of(said.v[said.n - 1]), say("%s: %lld numbers were asked for and 0 of them were wrong, by the machine and by the printed c", stem, asked));
        (*home)++;
    }
    check_seal_result(stem, says_nested, says_closed, a_seal.r);
#endif
}

#ifndef _WIN32
typedef struct {
    size_t idx;
    long long weight;
} JobOrder;

static long long law_weight(const char *path, const Re *goes) {
    char *src = slurp(path, NULL);
    if (!src) return 0;
    long long w = (long long)strlen(src);
    if (matches(goes, src)) {
        w += 1000000LL;
        // prioritize files with large explicit loop bounds (e.g. `100003 times`, `each k < 300000`) so the slowest -O0 runs start at t=0
        for (const char *p = src; *p; p++) {
            if (isdigit((unsigned char)*p)) {
                char *e = NULL;
                long long v = strtoll(p, &e, 10);
                if (v > 0 && v <= 10000000LL) w += v * 16;
                if (e > p) p = e - 1;
            }
        }
    }
    free(src);
    return w;
}

static int by_weight_desc(const void *a, const void *b) {
    const JobOrder *x = (const JobOrder *)a, *y = (const JobOrder *)b;
    if (x->weight != y->weight) return x->weight > y->weight ? -1 : 1;
    return x->idx < y->idx ? -1 : x->idx > y->idx ? 1 : 0;
}
#endif

int main(int argc, char **argv) {
    if (argc < 2) die("law FOLDER [NAME...]");
    bad = 0; good = 0;
    char *root = real("."), *folder = real(argv[1]), *out = at_path(root, ".build/law");
#ifdef _WIN32
    const char *glean = getenv("GLEAN") ? getenv("GLEAN") : at_path(root, ".build/toolchain/bin/glean.exe");
    const char *cc = getenv("CC") ? getenv("CC") : "clang";
#else
    const char *glean = getenv("GLEAN") ? getenv("GLEAN") : at_path(root, ".build/toolchain/bin/glean"), *cc = getenv("CC") ? getenv("CC") : "cc";
#endif
    const char *shown = strrchr(folder, '/') ? strrchr(folder, '/') + 1 : folder;
    mkdirs(out);
    Re *nested = own("^world\\s+\\w+\\s+nested\\s+where\\b", 1), *closed = own("^world\\s+\\w+\\s+closed\\s+where\\b", 1), *goes = own("^journey\\s+\\w+", 1);
    // what the printed c of a whole program needs beside it stands in the toolchain, with glean
    char *bin = real(glean); if (strrchr(bin, '/')) *strrchr(bin, '/') = 0;
    char *beside = say("%s/../lib/glean", bin);
    int programs = 0, home = 0;
    List all = listdir(folder), laws = {0}, selected = {0};
    for (size_t i = 0; i < all.n; i++) if (ends(all.v[i], ".glean")) push(&laws, all.v[i]);
    if (!laws.n) told(0, say("no glean file found in %s", shown));
    int names = argc - 2, matched = 0, *hits = need(sizeof *hits * (size_t)(names + 1));
    for (size_t f = 0; f < laws.n; f++) {
        char *stem = keep(laws.v[f], strlen(laws.v[f]) - 6);
        if (names) { int any = 0; for (int k = 0; k < names; k++) if (starts(stem, argv[k + 2])) { hits[k]++; any = 1; } if (!any) continue; }
        matched++;
        push(&selected, laws.v[f]);
    }
    LawCtx ctx = { folder, out, glean, cc, beside, nested, closed, goes };
#ifdef _WIN32
    for (size_t f = 0; f < selected.n; f++) check_one_law(&ctx, selected.v[f], 0, &programs, &home);
#else
    int jobs = default_jobs("GLEAN_LAW_JOBS", 12);
    if (jobs <= 1) {
        for (size_t f = 0; f < selected.n; f++) check_one_law(&ctx, selected.v[f], 0, &programs, &home);
    } else if (selected.n == 1) {
        check_one_law(&ctx, selected.v[0], 1, &programs, &home);
    } else {
        size_t n = selected.n;
        long ppid = (long)getpid();
        JobOrder *order = need(sizeof *order * n);
        for (size_t i = 0; i < n; i++) {
            order[i].idx = i;
            order[i].weight = law_weight(at_path(folder, selected.v[i]), goes);
        }
        // launch heaviest journey files first to minimize tail latency while replaying output in exact sorted order
        qsort(order, n, sizeof *order, by_weight_desc);
        pid_t *pids = need(sizeof *pids * n);
        int *failed = need(sizeof *failed * n);
        char **out_files = need(sizeof *out_files * n);
        char **meta_files = need(sizeof *meta_files * n);
        for (size_t i = 0; i < n; i++) {
            out_files[i] = say("%s/.job_%ld_%zu.out", out, ppid, i);
            meta_files[i] = say("%s/.job_%ld_%zu.meta", out, ppid, i);
        }
        int outer_jobs = jobs >= 4 ? (jobs + 3) / 4 : jobs;
        if (outer_jobs < 2 && jobs >= 2) outer_jobs = 2;
        size_t next = 0;
        int active = 0;
        while (next < n || active > 0) {
            while (active < outer_jobs && next < n) {
                size_t idx = order[next++].idx;
                unlink(out_files[idx]);
                unlink(meta_files[idx]);
                fflush(NULL);
                pid_t pid = fork();
                if (pid < 0) die("fork: %s", strerror(errno));
                if (!pid) {
                    int fd = open(out_files[idx], O_WRONLY | O_CREAT | O_TRUNC, 0666);
                    if (fd < 0) _exit(126);
                    if (dup2(fd, 1) < 0) _exit(126);
                    close(fd);
                    good = 0; bad = 0;
                    int p_cnt = 0, h_cnt = 0;
                    check_one_law(&ctx, selected.v[idx], 1, &p_cnt, &h_cnt);
                    fflush(stdout);
                    char *meta = say("%d %d %d %d\n", good, bad, p_cnt, h_cnt);
                    spit(meta_files[idx], meta, strlen(meta));
                    _exit(0);
                }
                pids[idx] = pid;
                active++;
            }
            if (active == 0) break;
            int st = 0;
            pid_t w = waitpid(-1, &st, 0);
            if (w < 0) { if (errno == EINTR) continue; die("waitpid: %s", strerror(errno)); }
            for (size_t i = 0; i < n; i++) {
                if (pids[i] == w) {
                    pids[i] = 0;
                    active--;
                    if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) failed[i] = 1;
                    break;
                }
            }
        }
        for (size_t i = 0; i < n; i++) {
            size_t out_n = 0;
            char *buf = slurp(out_files[i], &out_n);
            if (buf && out_n) fwrite(buf, 1, out_n, stdout);
            free(buf);
            unlink(out_files[i]);
            char *meta = slurp(meta_files[i], NULL);
            unlink(meta_files[i]);
            int g = 0, b = 0, p_cnt = 0, h_cnt = 0;
            if (!failed[i] && meta && sscanf(meta, "%d %d %d %d", &g, &b, &p_cnt, &h_cnt) == 4) {
                good += g; bad += b; programs += p_cnt; home += h_cnt;
            } else {
                char *stem = keep(selected.v[i], strlen(selected.v[i]) - 6);
                told(0, say("%s: worker failed", stem));
            }
            free(meta);
        }
        fflush(stdout);
        free(order); free(pids); free(failed); free(out_files); free(meta_files);
    }
#endif
    for (int k = 0; k < names; k++) if (!hits[k]) told(0, say("no law matching filter %s in %s", argv[k + 2], shown));
    if (!matched || (!good && !bad)) told(0, say("no law checks executed in %s", shown));
    if (programs && programs == home && !bad) printf("machine: %d %s out and back on one page of 4096 bytes and one bank, each returned\n", programs, programs == 1 ? "program" : "programs");
    printf("%d passes and %d failures\n", good, bad);
    return bad > 0;
}
