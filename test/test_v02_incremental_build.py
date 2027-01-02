#!/usr/bin/env python3
"""Live verification, negative controls, and benchmarks for V02 incremental/parallel build & parallel laws.

Fail-closed under `python3 -B -O` (explicit runtime checks, zero hardcoded host paths).
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

MIN_AXIOM_REPORTS = 194
AXIOM_RE = re.compile(r"(\d+) axiom reports checked")
TIME_RE = re.compile(r"in \d+\.\d\d s")


def die(msg: str) -> None:
    sys.stderr.write(f"FAIL: {msg}\n")
    raise SystemExit(1)


def check(cond: bool, msg: str) -> None:
    if not cond:
        die(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_cmd(
    cmd: list[str],
    cwd: Path,
    extra_env: dict[str, str] | None = None,
) -> tuple[int, str, str, float]:
    env = dict(os.environ)
    if extra_env:
        env.update(extra_env)
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    dt = time.perf_counter() - t0
    return proc.returncode, proc.stdout, proc.stderr, dt


def parse_trace(stderr: str) -> dict[str, list[str]]:
    events: dict[str, list[str]] = {}
    for line in stderr.splitlines():
        if not line.startswith("[build] "):
            continue
        parts = line[len("[build] "):].split()
        if len(parts) >= 2:
            events.setdefault(parts[0], []).append(parts[1])
    return events


def verify_step_immutable(repo: Path, expected_sha256: str) -> None:
    got = sha256_file(repo / "src" / "glean" / "step.lean")
    check(
        got == expected_sha256,
        f"src/glean/step.lean sha256 drift: got {got}, expected {expected_sha256}",
    )


def verify_build_output(rc: int, out: str, err: str, label: str) -> int:
    check(rc == 0, f"{label}: make build failed (rc={rc})\nSTDOUT:\n{out}\nSTDERR:\n{err}")
    m = AXIOM_RE.search(out)
    check(m is not None, f"{label}: missing '<N> axiom reports checked' in stdout:\n{out}")
    n_axioms = int(m.group(1))
    check(
        n_axioms >= MIN_AXIOM_REPORTS,
        f"{label}: expected >= {MIN_AXIOM_REPORTS} axiom reports checked, got {n_axioms}\n{out}",
    )
    check("glean 0.10.1" in out, f"{label}: missing 'glean 0.10.1' in stdout:\n{out}")
    return n_axioms


def normalize_law_output(text: str) -> list[str]:
    return [TIME_RE.sub("in <T> s", line) for line in text.splitlines()]


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify V02 incremental+parallel build and parallel laws.")
    ap.add_argument("--skip-cold", action="store_true", help="Skip rm -rf .build cold benchmark")
    ap.add_argument("--skip-serial-laws", action="store_true", help="Skip GLEAN_LAW_JOBS=1 comparison")
    args = ap.parse_args()

    repo = Path(__file__).resolve().parent.parent
    step_baseline_sha256 = sha256_file(repo / "src" / "glean" / "step.lean")
    verify_step_immutable(repo, step_baseline_sha256)

    # 1. Cold make build
    if not args.skip_cold:
        build_dir = repo / ".build"
        if build_dir.exists():
            shutil.rmtree(build_dir)
        rc, out, err, cold_s = run_cmd(["make", "build"], repo, {"GLEAN_BUILD_TRACE": "1"})
        n_axioms = verify_build_output(rc, out, err, "cold make build")
        ev = parse_trace(err)
        check(len(ev.get("lean-compile", [])) == 15, f"cold build expected 15 lean compiles, got {ev.get('lean-compile')}")
        check(len(ev.get("cc-compile", [])) == 14, f"cold build expected 14 cc compiles, got {ev.get('cc-compile')}")
        check("glean" in ev.get("link", []), f"cold build expected link glean, got {ev.get('link')}")
        print(f"PASS [1/6] cold make build: {cold_s:.3f} s (15 lean + 14 c + link, {n_axioms} axioms)")
    else:
        rc, out, err, _ = run_cmd(["make", "build"], repo)
        n_axioms = verify_build_output(rc, out, err, "warm ensure make build")
        print(f"SKIP [1/6] cold make build (--skip-cold, {n_axioms} axioms)")

    # 2. 0-dirty make build
    rc, out, err, zero_s = run_cmd(["make", "build"], repo, {"GLEAN_BUILD_TRACE": "1"})
    n_axioms = verify_build_output(rc, out, err, "0-dirty make build")
    ev = parse_trace(err)
    check(len(ev.get("lean-compile", [])) == 0, f"0-dirty compiled lean unexpectedly: {ev.get('lean-compile')}")
    check(len(ev.get("lean-hit", [])) == 15, f"0-dirty expected 15 lean hits, got {len(ev.get('lean-hit', []))}")
    check(len(ev.get("machine-gen", [])) == 0, f"0-dirty regenerated glean_machine.inc unexpectedly")
    check("glean_machine.inc" in ev.get("machine-hit", []), "0-dirty expected machine-hit")
    check(len(ev.get("cc-compile", [])) == 0, f"0-dirty compiled C unexpectedly: {ev.get('cc-compile')}")
    check(len(ev.get("cc-hit", [])) == 14, f"0-dirty expected 14 cc hits, got {len(ev.get('cc-hit', []))}")
    check("glean" in ev.get("link-hit", []), "0-dirty expected link-hit glean")
    check(zero_s < 1.0, f"0-dirty make build too slow: {zero_s:.3f} s (target < 1.0 s)")
    print(f"PASS [2/6] 0-dirty make build: {zero_s:.3f} s (< 1.0 s, 15/15 lean hits, 14/14 c hits, link hit, {n_axioms} axioms)")

    # 3. 1-file-dirty make build (src/glean.lean with a real def so Lean + glean.o + link all execute)
    glean_lean = repo / "src" / "glean.lean"
    orig_glean_bytes = glean_lean.read_bytes()
    try:
        glean_lean.write_bytes(orig_glean_bytes + b"\nprivate def _v02ProbeSentinel : Nat := 42\n")
        rc, out, err, one_dirty_s = run_cmd(["make", "build"], repo, {"GLEAN_BUILD_TRACE": "1"})
        verify_build_output(rc, out, err, "1-file-dirty make build")
        ev = parse_trace(err)
        check(ev.get("lean-compile") == ["glean"], f"1-dirty expected only ['glean'] compiled, got {ev.get('lean-compile')}")
        check(len(ev.get("lean-hit", [])) == 14, f"1-dirty expected 14 lean hits, got {len(ev.get('lean-hit', []))}")
        check("glean_machine.inc" in ev.get("machine-hit", []), "1-dirty expected machine-hit")
        check(ev.get("cc-compile") == ["glean.o"], f"1-dirty expected only ['glean.o'] compiled, got {ev.get('cc-compile')}")
        check(len(ev.get("cc-hit", [])) == 13, f"1-dirty expected 13 cc hits, got {len(ev.get('cc-hit', []))}")
        check("glean" in ev.get("link", []), "1-dirty expected relink of glean")
        check(one_dirty_s < 15.0, f"1-dirty make build too slow: {one_dirty_s:.3f} s (target < 15.0 s)")
        print(f"PASS [3/6] 1-file-dirty make build (src/glean.lean): {one_dirty_s:.3f} s (< 15.0 s, 1 lean + 1 c + link)")
    finally:
        glean_lean.write_bytes(orig_glean_bytes)
    # restore clean build state
    rc, out, err, _ = run_cmd(["make", "build"], repo)
    verify_build_output(rc, out, err, "post-1-dirty restore build")

    # 4. NC-LEAN-DEP-BUST: upstream edits MUST invalidate downstream modules
    # Chain A: src/glean/protocol.lean -> glean.speak -> glean_machine.inc
    proto_lean = repo / "src" / "glean" / "protocol.lean"
    orig_proto_bytes = proto_lean.read_bytes()
    try:
        proto_lean.write_bytes(orig_proto_bytes + b"\n-- v02_nc_dep_bust_protocol\n")
        rc, out, err, dep_a_s = run_cmd(["make", "build"], repo, {"GLEAN_BUILD_TRACE": "1"})
        verify_build_output(rc, out, err, "NC-LEAN-DEP-BUST protocol")
        ev = parse_trace(err)
        compiled = set(ev.get("lean-compile", []))
        hits = set(ev.get("lean-hit", []))
        check("glean.protocol" in compiled, f"NC-LEAN-DEP-BUST: glean.protocol not re-elaborated: {compiled}")
        check("glean.speak" in compiled, f"NC-LEAN-DEP-BUST: downstream glean.speak not re-elaborated: {compiled}")
        check("glean_machine.inc" in ev.get("machine-gen", []), "NC-LEAN-DEP-BUST: downstream glean_machine.inc not regenerated")
        check({"glean.step", "glean.opt", "model"}.issubset(hits), f"NC-LEAN-DEP-BUST: unrelated modules busted: hits={hits}")
    finally:
        proto_lean.write_bytes(orig_proto_bytes)

    # Chain B: src/history.lean -> worker -> glean
    hist_lean = repo / "src" / "history.lean"
    orig_hist_bytes = hist_lean.read_bytes()
    try:
        hist_lean.write_bytes(orig_hist_bytes + b"\n-- v02_nc_dep_bust_history\n")
        rc, out, err, dep_b_s = run_cmd(["make", "build"], repo, {"GLEAN_BUILD_TRACE": "1"})
        verify_build_output(rc, out, err, "NC-LEAN-DEP-BUST history")
        ev = parse_trace(err)
        compiled = set(ev.get("lean-compile", []))
        check({"history", "worker", "glean"}.issubset(compiled), f"NC-LEAN-DEP-BUST: downstream worker/glean not re-elaborated: {compiled}")
    finally:
        hist_lean.write_bytes(orig_hist_bytes)
    rc, out, err, _ = run_cmd(["make", "build"], repo)
    verify_build_output(rc, out, err, "post-NC-LEAN-DEP-BUST restore build")
    print(f"PASS [4/6] NC-LEAN-DEP-BUST: protocol->speak->machine.inc ({dep_a_s:.2f} s) & history->worker->glean ({dep_b_s:.2f} s)")

    # 5. NC-AXIOM-TAMPER: tampering with or deleting .build/glean.speak.log AND flipping 1 byte in
    # theorem-bearing .build/glean.protocol.log MUST bust stamps & trigger fresh lean re-elaboration
    speak_log = repo / ".build" / "glean.speak.log"
    check(speak_log.is_file(), f"missing {speak_log}")
    speak_log.write_bytes(speak_log.read_bytes() + b"\n")
    rc, out, err, tamper_speak_s = run_cmd(["make", "build"], repo, {"GLEAN_BUILD_TRACE": "1"})
    verify_build_output(rc, out, err, "NC-AXIOM-TAMPER speak.log tamper")
    ev = parse_trace(err)
    check("glean.speak" in ev.get("lean-compile", []), f"NC-AXIOM-TAMPER speak.log did not bust glean.speak: {ev}")

    speak_log.unlink()
    rc, out, err, tamper_del_s = run_cmd(["make", "build"], repo, {"GLEAN_BUILD_TRACE": "1"})
    verify_build_output(rc, out, err, "NC-AXIOM-TAMPER speak.log unlink")
    ev = parse_trace(err)
    check("glean.speak" in ev.get("lean-compile", []), f"NC-AXIOM-TAMPER unlink did not bust glean.speak: {ev}")

    proto_log = repo / ".build" / "glean.protocol.log"
    check(proto_log.is_file(), f"missing {proto_log}")
    raw = bytearray(proto_log.read_bytes())
    check(len(raw) > 0, f"empty {proto_log}")
    raw[0] ^= 0x01
    proto_log.write_bytes(bytes(raw))
    rc, out, err, tamper_proto_s = run_cmd(["make", "build"], repo, {"GLEAN_BUILD_TRACE": "1"})
    n_axioms_t = verify_build_output(rc, out, err, "NC-AXIOM-TAMPER protocol.log 1-byte flip")
    ev = parse_trace(err)
    check("glean.protocol" in ev.get("lean-compile", []), f"NC-AXIOM-TAMPER flip did not bust glean.protocol: {ev}")
    print(
        f"PASS [5/6] NC-AXIOM-TAMPER: speak.log tamper ({tamper_speak_s:.2f} s), "
        f"speak.log unlink ({tamper_del_s:.2f} s), & protocol.log 1-byte flip ({tamper_proto_s:.2f} s) "
        f"all busted stamp & re-verified {n_axioms_t} axioms"
    )

    # 6. Parallel make laws vs serial GLEAN_LAW_JOBS=1 equivalence & speedup
    glean_bin = str(repo / ".build" / "toolchain" / "bin" / "glean")
    rc_par, out_par, err_par, par_s = run_cmd([glean_bin, "--laws", "examples"], repo)
    check(rc_par == 0, f"parallel glean --laws examples failed (rc={rc_par})\n{out_par}\n{err_par}")
    check("118 passes and 0 failures" in out_par, f"parallel laws missing '118 passes and 0 failures':\n{out_par}")
    check(
        "machine: 13 programs out and back on one page of 4096 bytes and one bank, each returned" in out_par,
        f"parallel laws missing machine summary:\n{out_par}",
    )
    law_dir = repo / ".build" / "law"
    leftover = [p.name for p in law_dir.iterdir() if p.name.startswith(".job_") or p.name.startswith(".sub_")]
    check(len(leftover) == 0, f"stray temp files left in .build/law: {leftover}")

    if not args.skip_serial_laws:
        rc_ser, out_ser, err_ser, ser_s = run_cmd(
            [glean_bin, "--laws", "examples"], repo, {"GLEAN_LAW_JOBS": "1"}
        )
        check(rc_ser == 0, f"serial glean --laws examples failed (rc={rc_ser})\n{out_ser}\n{err_ser}")
        norm_par = normalize_law_output(out_par)
        norm_ser = normalize_law_output(out_ser)
        check(
            len(norm_par) == len(norm_ser),
            f"line count mismatch: parallel={len(norm_par)} vs serial={len(norm_ser)}",
        )
        check(
            norm_par == norm_ser,
            "parallel vs serial laws output diverged after timestamp normalization",
        )
        speedup = ser_s / par_s if par_s > 0 else 0.0
        check(speedup >= 2.5, f"parallel laws speedup too low: {speedup:.2f}x (ser={ser_s:.2f}s, par={par_s:.2f}s)")
        print(
            f"PASS [6/6] parallel laws: {par_s:.3f} s vs serial {ser_s:.3f} s ({speedup:.2f}x speedup, "
            f"{len(norm_par)} lines byte-identical after timing normalization, 118/118 passes)"
        )
    else:
        print(f"PASS [6/6] parallel laws: {par_s:.3f} s (118/118 passes, --skip-serial-laws)")

    verify_step_immutable(repo, step_baseline_sha256)
    print("ALL V02 INCREMENTAL BUILD & PARALLEL LAWS CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
