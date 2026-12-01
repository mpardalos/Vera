#!/usr/bin/env python3
"""Run vera btor-check on a corpus and/or seeded small BTOR2 models."""

import argparse
import csv
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import shutil
import signal
import subprocess
import time


def fuzz_model(rng):
    """A modular counter or bitwise recurrence with a single bad value."""
    width = rng.randint(2, 8)
    limit = 1 << width
    init, step, bad = (rng.randrange(limit) for _ in range(3))
    op = rng.choice(["add", "xor", "and", "or", "mul"])
    return f"""1 sort bitvec 1
2 sort bitvec {width}
3 constd 2 {init}
4 constd 2 {step}
5 state 2
6 init 2 5 3
7 {op} 2 5 4
8 next 2 5 7
9 constd 2 {bad}
10 eq 1 5 9
11 bad 10
"""


def run_case(args, case):
    index, model = case
    case_dir = args.output / str(index)
    case_dir.mkdir()
    artifacts = case_dir / "artifacts"
    cmd = [args.vera, "btor-check", str(model), "--output-dir", str(artifacts),
           "--model-checker", args.model_checker, "--solver", args.solver]
    start = time.monotonic()
    with (case_dir / "vera.log").open("w") as log:
        with subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT,
                              start_new_session=True) as proc:
            try:
                code = proc.wait(timeout=args.timeout)
                outcome = {0: "verified", 1: "rejected", 10: "counterexample",
                           11: "checker-unknown", 12: "solver-unknown"}.get(code, "error")
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                outcome = "timeout"
    elapsed = time.monotonic() - start
    result = artifacts / "checker.result"
    checker_result = result.read_text().strip() if result.exists() else ""
    timing = artifacts / "timings.tsv"
    stages = dict(line.split("\t") for line in timing.read_text().splitlines()) if timing.exists() else {}
    return [index, model, args.model_checker, args.solver, checker_result, outcome,
            f"{elapsed:.6f}", stages.get("model-check", ""), stages.get("generate-queries", "")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="*", type=Path, help="BTOR2 files or corpus directories")
    parser.add_argument("--model-checker", required=True)
    parser.add_argument("--solver", required=True, choices=["z3", "cvc5", "bitwuzla"])
    parser.add_argument("--output", required=True, type=Path, help="new results directory")
    parser.add_argument("--vera", default="vera", help="path to the built Vera executable")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--timeout", type=float, default=60, help="wall seconds per model")
    parser.add_argument("--fuzz", type=int, default=0, metavar="COUNT")
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    if args.jobs < 1 or args.fuzz < 0 or args.timeout <= 0:
        parser.error("jobs and timeout must be positive and fuzz must be nonnegative")
    if shutil.which(args.vera) is None:
        parser.error(f"Vera executable not found: {args.vera}")
    models = []
    for path in args.inputs:
        if path.is_dir():
            models.extend(sorted(path.rglob("*.btor2")))
        elif path.is_file():
            models.append(path)
        else:
            parser.error(f"missing input {path}")
    if not models and not args.fuzz:
        parser.error("supply input models or --fuzz COUNT")
    args.output.mkdir(parents=True)
    if args.fuzz:
        generated = args.output / "generated"
        generated.mkdir()
        rng = random.Random(args.seed)
        for i in range(args.fuzz):
            model = generated / f"seed-{args.seed}-{i}.btor2"
            model.write_text(fuzz_model(rng))
            models.append(model)

    counts = Counter()
    safe = 0
    with (args.output / "summary.csv").open("w", newline="") as summary:
        writer = csv.writer(summary)
        writer.writerow(["case", "model", "model_checker", "solver", "checker_result",
                         "outcome", "elapsed_s", "model_check_s", "generate_queries_s"])
        with ThreadPoolExecutor(args.jobs) as pool:
            for row in pool.map(lambda case: run_case(args, case), enumerate(models)):
                writer.writerow(row)
                summary.flush()
                safe += row[4] == "safe"
                counts[row[5]] += 1
    print(", ".join(f"{name}={n}" for name, n in sorted(counts.items())))
    print(f"Certificates verified: {counts['verified']}/{safe} checker-reported safe models")


if __name__ == "__main__":
    main()
