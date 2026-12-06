#!/usr/bin/env python3
"""Fuzz Vera's BTOR2 certificate checker with one FuzzBtor2 model per seed."""

import argparse
from collections import Counter
import csv
from itertools import count
import os
from pathlib import Path
import shlex
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CASES = ("self", "ic3", "kind")
REFINEMENTS = ("refinement-properties", "refinement-reset", "refinement-transition")
NORMAL = {"verified", "property-rejected", "counterexample"}
INCONCLUSIVE = {"timeout", "checker-unknown", "solver-unknown"}


def execute(command, directory, stdout, stderr, timeout):
    with (directory / stdout).open("wb") as out, (directory / stderr).open("wb") as err:
        with subprocess.Popen(command, cwd=directory, stdout=out, stderr=err,
                              start_new_session=True) as proc:
            try:
                return proc.wait(timeout=timeout)
            except (subprocess.TimeoutExpired, KeyboardInterrupt) as exc:
                os.killpg(proc.pid, signal.SIGKILL)
                if isinstance(exc, KeyboardInterrupt):
                    raise
                return None


def check(args, model, case):
    directory = model.parent / case
    directory.mkdir()
    artifacts = directory / "artifacts"
    checker = shlex.quote(str(HERE / "self_certificate.py")) if case == "self" else f"rIC3 --engine {case}"
    code = execute([args.vera, "btor-check", model, "--model-checker", checker,
                    "--solver", args.solver, "--output-dir", artifacts],
                   directory, "vera.stdout", "vera.stderr", args.timeout)
    result = artifacts / "checker.result"
    verdict = result.read_text().strip() if result.exists() else ""
    if code is None:
        return "timeout", verdict
    if code == 1 and verdict == "safe":
        if case != "self":
            return "certificate-rejected", verdict
        # SAT on the base case or induction alone is ordinary for arbitrary models.
        if any((artifacts / f"{name}.model").exists() for name in REFINEMENTS):
            return "refinement-rejected", verdict
        if all((artifacts / f"{name}.stdout").read_text().strip() == "unsat"
               for name in REFINEMENTS):
            return "property-rejected", verdict
        return "solver-unknown", verdict
    if code == 2:
        # Vera records the engine's verdict before opening or checking a witness.
        return ("witness-error" if verdict else "engine-error"), verdict
    return {0: "verified", 10: "counterexample", 11: "checker-unknown",
            12: "solver-unknown"}.get(code, f"error({code})"), verdict


def run_seed(args, directory, seed):
    model = directory / "model.btor2"
    output = directory / "generator.stdout"
    code = execute([args.fuzzer, "--seed", str(seed), "--max-depth", str(args.max_depth)],
                   directory, output.name, "generator.stderr", args.timeout)
    if code != 0:
        outcome = "generator-timeout" if code is None else f"generator-error({code})"
        return {"generation": outcome}, ""
    # FuzzBtor2 can exit zero with a diagnostic instead of any BTOR2 nodes.
    with output.open("rb") as stream:
        tokens = (line.partition(b";")[0].split() for line in stream)
        first_node = next((fields for fields in tokens if fields), [])
    if not first_node or not first_node[0].isdigit():
        return {"generation": "generator-no-model"}, ""
    output.rename(model)

    results = {case: check(args, model, case) for case in CASES}
    outcomes = {case: outcome for case, (outcome, _) in results.items()}
    conflict = ""
    if "counterexample" in outcomes.values() and "verified" in outcomes.values():
        conflict = "verified-with-counterexample"
    elif {results["ic3"][1], results["kind"][1]} == {"safe", "unsafe"}:
        conflict = "engine-disagreement"
    return outcomes, conflict


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=0, help="first generator seed")
    parser.add_argument("--count", type=int, help="number of models (default: until interrupted)")
    parser.add_argument("--max-depth", type=int, default=4, help="FuzzBtor2 syntax tree depth")
    parser.add_argument("--timeout", type=float, default=30, help="seconds per invocation")
    parser.add_argument("--solver", default="z3", choices=["z3", "cvc5", "bitwuzla"])
    parser.add_argument("--vera", default=HERE.parents[1] / "_build/default/bin/main.exe")
    parser.add_argument("--fuzzer", default=HERE / "_tools/FuzzBtor2/fuzzbtor2")
    parser.add_argument("--output", type=Path, default=HERE / "runs", help="parent for run directories")
    args = parser.parse_args()
    if args.count is not None and args.count < 1:
        parser.error("--count must be positive")
    if not 0 <= args.seed < 2**31 or (args.count and args.seed + args.count > 2**31):
        parser.error("generator seeds must fit a nonnegative signed 32-bit integer")
    if not 0 < args.timeout < float("inf") or not 1 <= args.max_depth < 2**31:
        parser.error("supply a positive finite timeout and a positive 32-bit max-depth")
    for name in (args.vera, args.fuzzer, "rIC3", args.solver):
        if not shutil.which(name):
            parser.error(f"executable not found: {name}")
    args.vera = Path(shutil.which(args.vera)).resolve()
    args.fuzzer = Path(shutil.which(args.fuzzer)).resolve()

    args.output.mkdir(parents=True, exist_ok=True)
    campaign = Path(tempfile.mkdtemp(prefix="run-", dir=args.output.resolve()))
    latest = campaign / "latest"
    latest.symlink_to(campaign.name, target_is_directory=True)
    latest.replace(campaign.parent / "latest")
    for label in ("OK", "BAD"):
        (campaign / label).mkdir()
    print(campaign, flush=True)
    (campaign / "settings.txt").write_text(
        f"seed={args.seed}\ncount={args.count}\nmax_depth={args.max_depth}\ntimeout={args.timeout}\n"
        f"vera={args.vera}\nfuzzer={args.fuzzer}\nsolver={args.solver}\n")
    totals = Counter()
    findings = False
    seed_width = len(str(args.seed + args.count - 1)) if args.count else 10
    with (campaign / "summary.csv").open("w", newline="") as summary:
        writer = csv.writer(summary)
        writer.writerow(["seed", *CASES, "generation", "conflict"])
        try:
            for index in count() if args.count is None else range(args.count):
                seed = (args.seed + index) % 2**31
                with tempfile.TemporaryDirectory(dir=campaign) as work:
                    directory = Path(work)
                    outcomes, conflict = run_seed(args, directory, seed)
                    bad = conflict == "verified-with-counterexample" or any(
                        outcome in {"certificate-rejected", "refinement-rejected", "witness-error"}
                        or outcome.startswith("error(") for outcome in outcomes.values())
                    label = "BAD" if bad else "OK"
                    directory.rename(campaign / label / f"seed-{seed}")
                    writer.writerow([seed, *(outcomes.get(case, "") for case in CASES),
                                     outcomes.get("generation", ""), conflict])
                    summary.flush()
                totals.update(outcomes.values())
                findings |= bool(conflict) or any(
                    outcome not in NORMAL | INCONCLUSIVE for outcome in outcomes.values())
                columns = [f"{seed:>{seed_width}}", f"{label:<3}"]
                columns.extend(f"{case}={outcome:<20}" for case, outcome in outcomes.items())
                columns.append(conflict)
                print("  ".join(columns).rstrip(), flush=True)
        except KeyboardInterrupt:
            print("Interrupted. Completed seeds are available for inspection.")
            return 130
    print(", ".join(f"{name}={n}" for name, n in sorted(totals.items())))
    return int(findings)


if __name__ == "__main__":
    raise SystemExit(main())
