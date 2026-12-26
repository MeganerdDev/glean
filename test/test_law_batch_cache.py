#!/usr/bin/env python3
"""Standalone verification & benchmark suite for `glean --law-batch` seal-dir & content-hash cache.

Explicit fail-closed checks (safe under `python3 -B -O`), zero hardcoded host paths.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def die(msg: str) -> None:
    sys.stderr.write(f"FAIL: {msg}\n")
    raise SystemExit(1)


def check(cond: bool, msg: str) -> None:
    if not cond:
        die(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_cmd(cmd: list[str], cwd: Path | None = None) -> tuple[int, str, str, float]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    dt = time.perf_counter() - t0
    return proc.returncode, proc.stdout, proc.stderr, dt


def discover_archon_26_worlds(archon_dir: Path, colony_workflows_dir: Path) -> list[Path]:
    archon_worlds = [
        "prefix", "vault", "router", "pulsar", "trunk", "deliberate", "train", "jolt_wire",
    ]
    jolt_worlds = [
        "spec_tree_b32_mtp4", "h32_e8v_lattice_codec", "pulsar_cymatic_fold",
        "code_pld_n6", "rlvr_cont_b32_early_kill",
    ]
    train_worlds = [
        "train_sparse24_int8", "train_muon_ns5", "train_mod_n3a_grow", "train_revact_sp4",
        "train_sc049_proj", "train_n5_armour", "train_doubly_sparse24_s4", "train_online_lse_ce",
        "train_curriculum_rho1", "train_pulsar_harmonic_u51",
    ]
    libdense_dir = archon_dir.parent
    paths: list[Path] = []
    for w in archon_worlds:
        paths.append(archon_dir / "law" / f"{w}.lean")
    for w in jolt_worlds:
        paths.append(colony_workflows_dir / "glean-jolt" / "law" / f"{w}.lean")
    for w in train_worlds:
        paths.append(colony_workflows_dir / "glean-train" / "law" / f"{w}.lean")
    paths.append(colony_workflows_dir / "glean-deck" / "law" / "softwarp_core.lean")
    paths.append(colony_workflows_dir / "glean-hologlyph" / "law" / "pbit_hilbert_zeck.lean")
    paths.append(libdense_dir / "psheaf" / "law" / "psheaf_cohomology.lean")
    for p in paths:
        check(p.is_file(), f"missing world file: {p}")
    check(len(paths) == 26, f"expected 26 worlds, found {len(paths)}")
    return paths


def create_minimal_test_laws(tmp_laws_dir: Path) -> list[Path]:
    tmp_laws_dir.mkdir(parents=True, exist_ok=True)
    w1 = tmp_laws_dir / "alpha_law.lean"
    w1.write_text(
        "import glean.speak\n"
        "open glean\n\n"
        "world alpha_w closed where\n"
        "  registers\n"
        "    x[k < 1] : u64\n"
        "    y[k < 1] : u64\n\n"
        "law alpha_step(d) of alpha_w {\n"
        "  x[0] += y[0] + d\n"
        "  y[0] ^= x[0]\n"
        "}\n\n"
        "def main : IO Unit := speak \"\" alpha_w [alpha_step.c]\n",
        encoding="utf-8",
    )
    w2 = tmp_laws_dir / "beta_law.lean"
    w2.write_text(
        "import glean.speak\n"
        "open glean\n\n"
        "world beta_w closed where\n"
        "  registers\n"
        "    a[k < 1] : u64\n"
        "    b[k < 1] : u64\n\n"
        "law beta_step(d) of beta_w {\n"
        "  a[0] ^= b[0] + d\n"
        "  b[0] += a[0]\n"
        "}\n\n"
        "def main : IO Unit := speak \"\" beta_w [beta_step.c]\n",
        encoding="utf-8",
    )
    return [w1, w2]


def check_no_tmp_files(directory: Path) -> None:
    for p in directory.iterdir():
        check(".tmp." not in p.name, f"stray temp file left behind: {p}")


def test_backward_compat_defaults(glean_bin: Path, sample_law: Path) -> None:
    with tempfile.TemporaryDirectory(prefix="glean_compat_") as td:
        out_dir = Path(td) / "out"
        rc, out, err, _ = run_cmd([
            str(glean_bin), "--law-batch", str(out_dir), "--seal", str(sample_law),
        ])
        check(rc == 0, f"default --seal failed (rc={rc}): {out}\n{err}")
        stem = sample_law.stem
        inc_p = out_dir / f"{stem}.inc"
        seal_p = out_dir / f"{stem}.seal"
        check(inc_p.is_file() and inc_p.stat().st_size > 0, f"missing {inc_p}")
        check(seal_p.is_file() and seal_p.stat().st_size > 0, f"missing default {seal_p}")
        check_no_tmp_files(out_dir)

        # Without --seal, no .seal file should be created
        out_dir2 = Path(td) / "out_noseal"
        rc2, out2, err2, _ = run_cmd([
            str(glean_bin), "--law-batch", str(out_dir2), str(sample_law),
        ])
        check(rc2 == 0, f"no-seal --law-batch failed (rc={rc2}): {out2}\n{err2}")
        check((out_dir2 / f"{stem}.inc").is_file(), "missing .inc in no-seal mode")
        check(not (out_dir2 / f"{stem}.seal").exists(), "unexpected .seal in no-seal mode")
        check_no_tmp_files(out_dir2)
    print("PASS: backward-compatible default --seal and no-seal behavior")


def run_single_file_reference(
    glean_bin: Path, law_file: Path, ref_inc_dir: Path, ref_seal_dir: Path
) -> tuple[str, str, str]:
    stem = law_file.stem
    inc_path = ref_inc_dir / f"{stem}.inc"
    seal_path = ref_seal_dir / f"seal_{stem}.json"
    rc, out, err, _ = run_cmd([
        str(glean_bin), "--law-cuda", "--opt", "--cuda-occ",
        "--seal-out", str(seal_path), str(law_file),
    ])
    check(rc == 0, f"single-file glean failed on {law_file.name} (rc={rc}): {err}")
    inc_path.write_text(out, encoding="utf-8")
    return stem, sha256_file(inc_path), sha256_file(seal_path)


def test_full_cache_and_parity(
    glean_bin: Path, world_paths: list[Path], jobs: int, label: str
) -> None:
    with tempfile.TemporaryDirectory(prefix="glean_law_batch_") as td:
        base = Path(td)
        laws_copy_dir = base / "laws"
        laws_copy_dir.mkdir(parents=True, exist_ok=True)
        local_worlds: list[Path] = []
        for wp in world_paths:
            dst = laws_copy_dir / wp.name
            shutil.copy2(wp, dst)
            local_worlds.append(dst)

        inc_dir = base / "inc"
        seal_dir = base / "receipts"
        batch_flags = [
            str(glean_bin), "--law-batch", str(inc_dir),
            "-j", str(jobs),
            "--law-cuda", "--opt", "--cuda-occ",
            "--seal-dir", str(seal_dir),
            "--seal-prefix", "seal_",
            "--seal-ext", ".json",
            "--if-changed",
        ]
        batch_cmd = batch_flags + [str(p) for p in local_worlds]

        # 1. Cold run
        rc, out, err, t_cold = run_cmd(batch_cmd)
        check(rc == 0, f"cold --law-batch failed (rc={rc}): {out}\n{err}")
        check(inc_dir.is_dir() and seal_dir.is_dir(), "out/seal directories were not created")
        check_no_tmp_files(inc_dir)
        check_no_tmp_files(seal_dir)
        for p in local_worlds:
            stem = p.stem
            check((inc_dir / f"{stem}.inc").is_file(), f"missing .inc for {stem}")
            check((seal_dir / f"seal_{stem}.json").is_file(), f"missing seal for {stem}")
            check((inc_dir / f".{stem}.glean_stamp").is_file(), f"missing stamp for {stem}")
        print(f"METRIC [{label}] cold ({len(local_worlds)} worlds, -j {jobs}): {t_cold:.3f} s")

        # 2. Byte-exact parity vs single-file glean
        ref_inc_dir = base / "ref_inc"
        ref_seal_dir = base / "ref_receipts"
        ref_inc_dir.mkdir(parents=True, exist_ok=True)
        ref_seal_dir.mkdir(parents=True, exist_ok=True)
        ref_hashes: dict[str, tuple[str, str]] = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(jobs, len(local_worlds))) as ex:
            futs = [
                ex.submit(run_single_file_reference, glean_bin, wp, ref_inc_dir, ref_seal_dir)
                for wp in local_worlds
            ]
            for fut in concurrent.futures.as_completed(futs):
                stem, inc_h, seal_h = fut.result()
                ref_hashes[stem] = (inc_h, seal_h)
        for p in local_worlds:
            stem = p.stem
            got_inc = sha256_file(inc_dir / f"{stem}.inc")
            got_seal = sha256_file(seal_dir / f"seal_{stem}.json")
            exp_inc, exp_seal = ref_hashes[stem]
            check(got_inc == exp_inc, f"byte parity mismatch on {stem}.inc")
            check(got_seal == exp_seal, f"byte parity mismatch on seal_{stem}.json")
        print(f"PASS [{label}] byte-exact SHA-256 parity: {len(local_worlds)}/{len(local_worlds)} .inc + seal_*.json")

        # Record mtimes before warm check
        mtimes_before = {
            p.stem: (
                (inc_dir / f"{p.stem}.inc").stat().st_mtime_ns,
                (seal_dir / f"seal_{p.stem}.json").stat().st_mtime_ns,
            )
            for p in local_worlds
        }

        # 3. Warm 0-dirty (run 3 times to measure steady-state)
        warm_times_ms: list[float] = []
        for _ in range(3):
            rc, out, err, t_warm = run_cmd(batch_cmd)
            check(rc == 0, f"warm 0-dirty failed (rc={rc}): {out}\n{err}")
            warm_times_ms.append(t_warm * 1000.0)
        for p in local_worlds:
            cur = (
                (inc_dir / f"{p.stem}.inc").stat().st_mtime_ns,
                (seal_dir / f"seal_{p.stem}.json").stat().st_mtime_ns,
            )
            check(cur == mtimes_before[p.stem], f"warm 0-dirty unexpectedly rewrote {p.stem}")
        warm_med = sorted(warm_times_ms)[1]
        print(
            f"METRIC [{label}] warm 0-dirty: median={warm_med:.2f} ms "
            f"(runs={[round(x, 2) for x in warm_times_ms]})"
        )
        check(warm_med < 200.0, f"warm 0-dirty too slow: {warm_med:.2f} ms")

        # 4. mtime-only touch on source file (bytes unchanged) -> must remain cache hit
        target_world = local_worlds[0]
        target_stem = target_world.stem
        orig_stat = target_world.stat()
        os.utime(target_world, ns=(orig_stat.st_atime_ns, orig_stat.st_mtime_ns + 5_000_000_000))
        rc, out, err, t_touch = run_cmd(batch_cmd)
        check(rc == 0, f"mtime-touch warm failed (rc={rc}): {out}\n{err}")
        cur_target = (
            (inc_dir / f"{target_stem}.inc").stat().st_mtime_ns,
            (seal_dir / f"seal_{target_stem}.json").stat().st_mtime_ns,
        )
        check(cur_target == mtimes_before[target_stem], "mtime-only touch falsely invalidated cache")
        print(f"PASS [{label}] mtime-independent source hash hit ({t_touch * 1000.0:.2f} ms)")

        # 5. Warm 1-dirty + NC-1 (edited .lean source WITH preserved mtime!)
        time.sleep(0.02)
        orig_bytes = target_world.read_bytes()
        target_world.write_bytes(orig_bytes + b"\n-- nc1 benign edit\n")
        os.utime(target_world, ns=(orig_stat.st_atime_ns, orig_stat.st_mtime_ns))
        rc, out, err, t_one = run_cmd(batch_cmd)
        check(rc == 0, f"warm 1-dirty (NC-1) failed (rc={rc}): {out}\n{err}")
        check_no_tmp_files(inc_dir)
        check_no_tmp_files(seal_dir)
        new_target_mt = (
            (inc_dir / f"{target_stem}.inc").stat().st_mtime_ns,
            (seal_dir / f"seal_{target_stem}.json").stat().st_mtime_ns,
        )
        check(new_target_mt != mtimes_before[target_stem], "NC-1 failed: edited source did not bust cache")
        for p in local_worlds[1:]:
            cur = (
                (inc_dir / f"{p.stem}.inc").stat().st_mtime_ns,
                (seal_dir / f"seal_{p.stem}.json").stat().st_mtime_ns,
            )
            check(cur == mtimes_before[p.stem], f"1-dirty run unexpectedly rewrote clean world {p.stem}")
        print(f"METRIC [{label}] warm 1-dirty (NC-1, preserved mtime): {t_one:.3f} s (1/N rebuilt)")

        # Restore original source so parity checks apply cleanly
        target_world.write_bytes(orig_bytes)
        rc, out, err, _ = run_cmd(batch_cmd)
        check(rc == 0, f"restore source failed (rc={rc}): {out}\n{err}")

        # 6. NC-2: deleted & corrupted .inc and seal files bust stamp and self-heal
        t_inc = inc_dir / f"{target_stem}.inc"
        t_seal = seal_dir / f"seal_{target_stem}.json"
        exp_inc, exp_seal = ref_hashes[target_stem]

        # NC-2a: delete .inc
        t_inc.unlink()
        rc, out, err, _ = run_cmd(batch_cmd)
        check(rc == 0, f"NC-2a deleted .inc failed (rc={rc}): {out}\n{err}")
        check(sha256_file(t_inc) == exp_inc, "NC-2a failed: deleted .inc not regenerated byte-exact")

        # NC-2b: corrupt 1 byte in .inc (same file length!)
        corrupted = bytearray(t_inc.read_bytes())
        corrupted[0] ^= 0x01
        t_inc.write_bytes(bytes(corrupted))
        check(sha256_file(t_inc) != exp_inc, "NC-2b setup failed")
        rc, out, err, _ = run_cmd(batch_cmd)
        check(rc == 0, f"NC-2b corrupted .inc failed (rc={rc}): {out}\n{err}")
        check(sha256_file(t_inc) == exp_inc, "NC-2b failed: corrupted .inc did not bust stamp")

        # NC-2c: delete seal
        t_seal.unlink()
        rc, out, err, _ = run_cmd(batch_cmd)
        check(rc == 0, f"NC-2c deleted seal failed (rc={rc}): {out}\n{err}")
        check(sha256_file(t_seal) == exp_seal, "NC-2c failed: deleted seal not regenerated byte-exact")

        # NC-2d: corrupt 1 byte in seal (same file length!)
        corrupted_s = bytearray(t_seal.read_bytes())
        corrupted_s[0] ^= 0x01
        t_seal.write_bytes(bytes(corrupted_s))
        check(sha256_file(t_seal) != exp_seal, "NC-2d setup failed")
        rc, out, err, _ = run_cmd(batch_cmd)
        check(rc == 0, f"NC-2d corrupted seal failed (rc={rc}): {out}\n{err}")
        check(sha256_file(t_seal) == exp_seal, "NC-2d failed: corrupted seal did not bust stamp")
        print(f"PASS [{label}] NC-2 (deleted/corrupted .inc and seal bust stamp & self-heal)")

        # 7. NC-3: flag change (--opt toggled off) busts stamp
        time.sleep(0.02)
        mt_before_nc3 = t_inc.stat().st_mtime_ns
        no_opt_cmd = [a for a in batch_cmd if a != "--opt"]
        # Run NC-3 on single world subset for speed while verifying exact flag bust
        nc3_cmd = [a for a in batch_flags if a != "--opt"] + [str(target_world)]
        rc, out, err, _ = run_cmd(nc3_cmd)
        check(rc == 0, f"NC-3 (--opt toggled off) failed (rc={rc}): {out}\n{err}")
        check(t_inc.stat().st_mtime_ns != mt_before_nc3, "NC-3 failed: toggling --opt did not bust stamp")
        check(
            "\"opt\":false" in t_seal.read_text(encoding="utf-8")
            or sha256_file(t_seal) != exp_seal,
            "NC-3 failed: toggling --opt did not change seal output",
        )
        # Toggle --opt back on -> busts stamp again and restores exact --opt parity
        rc, out, err, _ = run_cmd(batch_flags + [str(target_world)])
        check(rc == 0, f"NC-3 restore --opt failed (rc={rc}): {out}\n{err}")
        check(sha256_file(t_inc) == exp_inc, "NC-3 failed: restoring --opt did not restore .inc parity")
        check(sha256_file(t_seal) == exp_seal, "NC-3 failed: restoring --opt did not restore seal parity")
        _ = no_opt_cmd
        print(f"PASS [{label}] NC-3 (--opt flag toggle busts stamp and restores byte parity)")


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    default_glean = repo_root / ".build" / "toolchain" / "bin" / "glean"

    parser = argparse.ArgumentParser(description="Verify & benchmark glean --law-batch cache")
    parser.add_argument("--glean", type=Path, default=default_glean, help="Path to glean binary")
    parser.add_argument(
        "--archon-pulsar-dir",
        type=Path,
        default=Path(os.environ["ARCHON_PULSAR_DIR"]) if "ARCHON_PULSAR_DIR" in os.environ else None,
        help="Optional path to archon-pulsar repo for full 26-world benchmark",
    )
    parser.add_argument(
        "--colony-workflows-dir",
        type=Path,
        default=Path(os.environ["COLONY_WORKFLOWS_DIR"]) if "COLONY_WORKFLOWS_DIR" in os.environ else None,
        help="Optional path to colony-workflows directory for sibling worlds",
    )
    parser.add_argument("-j", "--jobs", type=int, default=12, help="Parallel worker count")
    args = parser.parse_args()

    check(args.glean.is_file(), f"glean binary not found: {args.glean}")

    with tempfile.TemporaryDirectory(prefix="glean_synth_") as td:
        synth_worlds = create_minimal_test_laws(Path(td) / "laws")
        test_backward_compat_defaults(args.glean, synth_worlds[0])
        test_full_cache_and_parity(args.glean, synth_worlds, jobs=min(args.jobs, 4), label="synthetic-2w")

    if args.archon_pulsar_dir is not None:
        archon_dir = args.archon_pulsar_dir.resolve()
        cw_dir = (
            args.colony_workflows_dir.resolve()
            if args.colony_workflows_dir is not None
            else (archon_dir / ".." / ".." / ".." / ".." / ".." / "colony-workflows").resolve()
        )
        worlds_26 = discover_archon_26_worlds(archon_dir, cw_dir)
        test_full_cache_and_parity(args.glean, worlds_26, jobs=args.jobs, label="archon-pulsar-26w")

    print("ALL_CHECKS_PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
