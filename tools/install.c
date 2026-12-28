// install: the toolchain linked into elan under the name glean. it is opt-in, and the default toolchain is left as it is.
#include "tool.h"

static void must(char *const argv[], const char *cwd) {
    Ran r = run(argv, (How){.cwd = cwd}); fputs(r.out, stdout); fputs(r.err, stderr);
    if (r.code) die("%s came back with %d", argv[0], r.code);
}
int main(void) {
    char *root = real("."), *src = at_path(root, ".build/toolchain");
#ifdef _WIN32
    const char *glean_rel = "bin/glean.exe";
    char *elan_cmd = "elan.exe", *lean_cmd = "lean.exe", *lake_cmd = "lake.exe";
#else
    const char *glean_rel = "bin/glean";
    char *elan_cmd = "elan", *lean_cmd = "lean", *lake_cmd = "lake";
#endif
    char *said = asked(ARGV(at_path(src, glean_rel), "--glean-version"), NULL), *v = strchr(said, ' ');
    if (!v) die("the toolchain does not say its version");
    char *version = keep(v + 1, strcspn(v + 1, " "));
    const char *home = getenv("XDG_DATA_HOME");
#ifdef _WIN32
    if (!home || !*home) home = getenv("LOCALAPPDATA");
    const char *uprof = getenv("USERPROFILE");
    char *base = (home && *home) ? at_path(home, "glean") : say("%s/.local/share/glean", uprof ? uprof : ".");
#else
    char *base = (home && *home) ? at_path(home, "glean") : say("%s/.local/share/glean", getenv("HOME"));
#endif
    char *dest = at_path(base, version);
    if (is_there(dest)) die("%s already exists. choose a fresh XDG_DATA_HOME or use the checkout directly.", dest);
    List rows = lines(asked(ARGV(elan_cmd, "toolchain", "list"), NULL));
    for (size_t i = 0; i < rows.n; i++) { char *row = strip(rows.v[i]); if (!strcmp(keep(row, strcspn(row, " \t")), "glean")) die("elan already has a toolchain named glean"); }
    mkdirs(base); copy_tree(src, dest);
    must(ARGV(elan_cmd, "toolchain", "link", "glean", dest), NULL);
    must(ARGV(lean_cmd, "+glean", "--glean-version"), NULL);
    must(ARGV(lake_cmd, "+glean", "env", lean_cmd, "--glean-version"), root);
    return 0;
}
