#!/usr/bin/env python3
"""Build once, run the same JS inputs in fresh processes, and compare stdout."""
import argparse
import csv
import os
from pathlib import Path
import re
import signal
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
WORK = ROOT / "out/js"
SUITE = WORK / "jsbench"
HOP = WORK / "hop"
LIB = HOP / "lib/hop/3.7.0"


def benchmarks():
    # The upstream aggregate has a duplicated proxy and an unexpanded CLASS name.
    groups = dict(re.findall(r'^BENCHMARKS_(\w+)="([^"]*)"', (SUITE / "BENCHMARKS.sh").read_text(), re.M))
    yield Path(os.environ.get("COIL_JS", ROOT.parent / "coil-js")).resolve() / "bench/js/squares.js"
    names = "OCTANE SUNSPIDER JETSTREAM SHOOTOUT BGLSTONE MICRO PROXY OTHER CLASS".split()
    yield from dict.fromkeys(SUITE / f for name in names for f in groups[name].split())


def build(source, directory, fast):
    binary = directory / ("fast" if fast else "hop")
    cmd = [ROOT / "hop-fast"] if fast else [HOP / "bin/hopc", "-Ox", "--safe"]
    binary.unlink(missing_ok=True)
    with binary.with_suffix(".build").open("wb") as log:
        with subprocess.Popen([*cmd, source, "-o", binary], cwd=SUITE, stdout=log,
                              stderr=log, start_new_session=True) as proc:
            try:
                if proc.wait(timeout=240):
                    raise subprocess.CalledProcessError(proc.returncode, proc.args)
            except (subprocess.TimeoutExpired, KeyboardInterrupt):
                os.killpg(proc.pid, signal.SIGKILL)
                raise
    return [binary, "-"]


def measure(cmd, args, path, limit):
    start = time.perf_counter()
    proc = subprocess.run([*cmd, *args], cwd=SUITE, capture_output=True, timeout=limit)
    elapsed = time.perf_counter() - start
    path.write_bytes(proc.stdout)
    path.with_suffix(".err").write_bytes(proc.stderr)
    proc.check_returncode()
    return elapsed, proc.stdout.split()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--arg", help="optional workload size passed to all engines")
    parser.add_argument("--limit", type=float, default=90)
    variants = parser.add_mutually_exclusive_group()
    variants.add_argument("--baseline", action="store_true")
    variants.add_argument("--fast-only", action="store_true")
    parser.add_argument("--reuse-baseline", action="store_true")
    args = parser.parse_args()
    if args.runs < 1 or args.limit <= 0:
        parser.error("--runs and --limit must be positive")
    if not (HOP / "bin/hopc").exists() or not (SUITE / "BENCHMARKS.sh").exists():
        parser.error("run bench/js/setup.sh to build Hopc and fetch jsbench")
    sources = list(benchmarks())
    keys = {s: s.relative_to(SUITE).as_posix() if s.is_relative_to(SUITE) else s.name
            for s in sources}
    unknown = set(args.names) - {n for s in sources for n in (keys[s], s.stem, s.parent.name)}
    if unknown:
        parser.error("unknown benchmark or group " + ", ".join(sorted(unknown)))
    directory = WORK / ("default" if args.arg is None else "scaled")
    os.environ["DYLD_LIBRARY_PATH"] = str(LIB)
    os.environ["LIBRARY_PATH"] = f"{LIB}:/opt/homebrew/lib:/opt/homebrew/opt/libuv/lib:/opt/homebrew/opt/openssl@4/lib"
    os.environ["CPATH"] = "/opt/homebrew/opt/libuv/include:/opt/homebrew/include"
    writer = csv.writer(sys.stdout)
    engines = ["node", "hop"] if args.baseline else ["node", "hop", "fast"]
    if args.fast_only:
        engines = ["node", "fast"]
    writer.writerow(["source", *engines])
    failed = False
    for source, key in keys.items():
        if args.names and not {key, source.stem, source.parent.name}.intersection(args.names):
            continue
        dest = directory / key
        dest.mkdir(exist_ok=True, parents=True)
        times = {k: [] for k in engines}
        errors = {}
        cmds = {"node": ["node", source]}
        for k in engines[1:]:
            try:
                if k == "hop" and args.reuse_baseline and (dest / k).is_file():
                    cmds[k] = [dest / k, "-"]
                else:
                    cmds[k] = build(source, dest, k == "fast")
            except (subprocess.SubprocessError, OSError) as exc:
                errors[k] = "BUILD"
                print(key, exc, file=sys.stderr)
        reference = None
        for trial in range(args.runs + (args.runs > 1)):
            for k in engines if trial % 2 == 0 else reversed(engines):
                if k in errors:
                    continue
                try:
                    elapsed, result = measure(cmds[k], [] if args.arg is None else [args.arg],
                                              dest / (k + ".stdout"), args.limit)
                    if k == "node" and reference is None:
                        reference = result
                    if not reference:
                        errors[k] = "UNVERIFIED"
                    elif result != reference:
                        errors[k] = "OUTPUT"
                    times[k].append(elapsed)
                except subprocess.TimeoutExpired:
                    errors[k] = "TIMEOUT"
                except (subprocess.CalledProcessError, OSError):
                    errors[k] = "RUN"
        writer.writerow([key, *(errors[k] if k in errors else
                                round(statistics.median(times[k][-args.runs:]), 6) for k in engines)])
        sys.stdout.flush()
        failed |= bool(errors)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
