# BTOR2 certificate fuzzing

## Generator

The repository includes an edited copy of [FuzzBtor2](https://github.com/CoriolisSP/FuzzBtor2)
at revision `9cee77fb85c22b77518c4611e708d6f53c6c7af7`. Its
`generator.cpp` restricts expression generation to Vera's supported operators.
The upstream [license](_tools/FuzzBtor2/LICENSE) is included with the source.

From the repository root:

```sh
make -C benchtest/fuzz/_tools/FuzzBtor2
benchtest/fuzz/_tools/FuzzBtor2/fuzzbtor2 --seed 10 > /tmp/seed-10.btor2
```

## Running the harness

From the repository root, build Vera with `dune build`. Put `rIC3` and `z3`
on PATH. The runner uses the generator built above and the worktree's Vera
executable. To run 100 models (300 cases), or run until Ctrl-C, respectively:

```sh
python3 benchtest/fuzz/run.py --count 100
python3 benchtest/fuzz/run.py
```

Each seed generates one model, which all three cases pass to `vera btor-check`.
The self case copies the model to the certificate path. The other two cases
run `rIC3 --engine ic3` and `rIC3 --engine kind`. Each invocation gets 30
seconds by default. Use `--timeout` to change that limit and `--max-depth` to
change the generator's syntax tree depth (default 4).

### Reading and replaying a result

The runner prints a fresh directory under `benchtest/fuzz/runs/`. Its
`settings.txt` records the invocation settings and `summary.csv` records all
case outcomes in one row per completed seed. Each seed's logs and available
artifacts are saved under `OK/seed-<number>/` or `BAD/seed-<number>/`,
matching the terminal label.

- For a self-certificate, `property-rejected` means that base case or induction
  failed while all three refinement obligations passed. This is expected for
  arbitrary models. A satisfiable refinement obligation is a finding.
- For rIC3, `certificate-rejected` means Vera reached the SMT checks and at least
  one obligation was satisfiable. The corresponding `*.model` files identify
  which ones. `counterexample` means rIC3 returned an unsafe witness. Vera
  records the witness without validating it.
- `engine-error` means Vera exited with a tool error before recording a verdict.
  Inspect `artifacts/checker.stderr`. For `witness-error`, Vera had recorded
  the verdict before failing. Inspect `vera.stderr` and `artifacts/checker.result`.
- A conflict is flagged when Vera accepts a certificate for a model for which
  an engine returns a counterexample, or the engines give opposite verdicts.

To replay seed 36 from a depth-1 run:

```sh
python3 benchtest/fuzz/run.py --seed 36 --count 1 --max-depth 1
```

A finite run exits 1 if it found an unexpected rejection, conflict or error.
Unknowns and case timeouts are recorded as inconclusive. Ctrl-C stops the
current process group and leaves completed rows available for inspection.
