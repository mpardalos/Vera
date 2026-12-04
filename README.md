# Vera: A Verified Verilog Equivalence Checker

Vera is a formally verified Verilog-to-Verilog equivalence checker written in
Rocq. It checks whether two Verilog modules are semantically
equivalent by translating them to SMT-LIB and querying an SMT solver. The
translation and equivalence checking algorithm are proven correct using
machine-checked proofs.

## Getting Started

### Option A: Docker (recommended)

Requires Docker or Podman.

```bash
docker build . -t vera
docker run -it vera
```

This will drop you into a shell with all dependencies available. The first run
will download dependencies via Nix, which may take some time depending on your
connection.

### Option B: Nix (if you already have it)

If you have Nix with flakes enabled, you can skip Docker entirely:

```bash
nix develop
```

This gives you the same environment as the Docker container.

## Building

Once inside the development shell (via either method):

```bash
dune build
```

This type-checks all Rocq proofs and builds the extracted OCaml tool. It will also print the
list of axioms used by the top-level proof. They are standard logical axioms from the Rocq
standard library, which are known to be compatible with each other. You should see this
exact list in the output of the last command:

```
Axioms:
proof_irrelevance : forall (P : Prop) (p1 p2 : P), p1 = p2
functional_extensionality_dep :
  forall (A : Type) (B : A -> Type) (f g : forall x : A, B x),
  (forall x : A, f x = g x) -> f = g
Classical_Prop.classic : forall P : Prop, P \/ ~ P
```

You can also check 

```bash
grep -r "Admitted" vera/
```

This should return no results in the core proof files.

## Running the Benchmarks

The benchmarks compare Vera against EQY on the PULP-ELAU library.
From the development shell, you can run them as follows.

```bash
cd benchtest
./build.sh pulp-elau-8
```

You can swap the "8" for an arbitrary bitwidth to instantiate the benchmarks at.

Results are written to `benchtest/out/pulp-elau-<width>/summary.csv`.

By default, this will run the tests as described on the paper (1.5 hour time limit, CVC5
backend). To change these settings look for the section in the file marked with `---
SETTINGS`.

## Running Vera manually

Assuming you have two designs, module1.sv and module2.sv you would like to compare, you
could do this:

```bash
dune exec vera -- compare --solver=cvc5 module1.sv module2.sv
```

This parses the two Verilog modules, translates them to SMT-LIB, and checks
equivalence using cvc5.

You may also inspect the result of the Verilog-to-Verilog pipeline like so:

```bash
dune exec vera -- lower pre-smt module1.sv
```

Or the SMT translation of a single module

```bash
dune exec vera -- lower smt module1.sv
```

To write a BTOR2 model and the base-case and induction SMT queries:

```bash
dune exec vera -- to-btor test.sv
```

This creates `test.sv.btor2`, `test.sv.basecase.smt2`, and
`test.sv.induction.smt2` using the BTOR-to-SMT translation in `BtorToSMT.v`.
That translation currently supports only a subset of expressions, and its
induction query is unfinished.

Running the benchmarks will create many Vera-compatible designs inside
`benchtest/out/pulp-elau-<width>`, which you may use for testing.

## Repository Structure

- `vera/` -- Core Rocq proof development
- `bin/` -- OCaml driver and extraction
- `benchtest/` -- Benchmark suite (EPFL arithmetic benchmarks)
- `flake.nix` -- Nix development environment
- `Dockerfile` -- Docker setup for artifact evaluation

## BTOR2 certificate checks

Build with `dune build`. For a single model, choose a model checker executable,
an SMT solver (`z3`, `cvc5`, or `bitwuzla`), and a fresh output directory.

```bash
_build/default/bin/main.exe btor-check samples/btor/cerbtora_example/model.btor2 \
  --model-checker 'rIC3 --engine ic3' --solver z3 --output-dir /tmp/vera-example
```

Vera runs the `--model-checker` command through `/bin/sh`, appending the model,
counterexample, and certificate paths as three arguments in that order.
Exit 10 must produce a counterexample, exit 20 must produce a BTOR2 safety
certificate, and exit 0 with stdout `unknown` reports an inconclusive run.

For a safety certificate, Vera writes five replayable SMT-LIB queries and runs
the selected solver on each. A satisfiable obligation leaves a `.model` file
with the solver's SAT response and model. The run directory also contains tool
logs and `timings.tsv` with elapsed seconds for model checking, query generation,
and each solver invocation. The default directory is `MODEL.check`.

| Vera exit | Outcome |
| --- | --- |
| 0 | All five obligations were unsatisfiable |
| 1 | A satisfiable obligation rejected the certificate |
| 2 | An input, artifact, or tool error prevented completion |
| 10 | Model checker produced a counterexample (saved without verification) |
| 11 / 12 | Model checker / SMT solver returned unknown |

For a batch run, pass files or directories of original models. Directories are
searched recursively for `*.btor2`. The optional seeded generator adds small
bitvector recurrences to the corpus and saves the generated inputs for replay.

```bash
python3 benchtest/btor_check.py samples/btor/even --fuzz 100 --seed 42 \
  --vera _build/default/bin/main.exe --model-checker rIC3 --solver bitwuzla \
  --output /tmp/vera-batch --jobs 4 --timeout 30
```

Each numbered case retains its artifacts and Vera log. `summary.csv` records
the outcome and wall time per case, including errors and timeouts. The reported
coverage denominator includes every model for which Vera recorded a safe
model-checker result, including certificates it could not parse or check.

Run `bash bin/tests/btor-check.sh` after building for the CLI regression cases.
They exercise a real rIC3 counterexample and replay certificates through Z3,
including a certificate that passes the base case and fails induction.
