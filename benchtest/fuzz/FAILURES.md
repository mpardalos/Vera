# BTOR2 certificate fuzzing findings

Across 64 attempted seeds, Vera rejected seven k-induction certificates for the same reason. Each certificate added an auxiliary bit. Vera verified the IC3 certificate for each of those seven models. No accepted certificate conflicted with an rIC3 counterexample in this sample.

## K-induction certificates with auxiliary state

Seeds **36, 41, 48, 57, 58, 60, and 62** all failed reset and transition refinement. The certificate base case, induction step, and property refinement passed in every case.

Seed 36 illustrates the completeness issue. The original bad bit starts at zero and holds its value. The certificate adds a bit that starts at one and holds its value. Every original execution therefore extends to a certificate execution by choosing one for the extra bit at every step. Vera's reset query leaves the extra bit free and asks whether any certificate reset equation can be violated. Z3 can choose zero. The transition query likewise lets Z3 choose a next value different from the bit's current value. [Refinement query definitions](../../vera/BtorToSMT.v)

To isolate the cause, we replayed all 14 failing queries in Z3, asking separately whether each state equation could be violated. In every query the two original-state equations gave `unsat`. Only the auxiliary-state equation gave `sat`. [Seed 36 model](runs/run-vurnxkcx/seed-36/model.btor2) · [Certificate](runs/run-vurnxkcx/seed-36/kind/artifacts/certificate.btor2) · [Reset countermodel](runs/run-vurnxkcx/seed-36/kind/artifacts/refinement-reset.model) · [Transition countermodel](runs/run-vurnxkcx/seed-36/kind/artifacts/refinement-transition.model)

## Failures before an SMT verdict

The counts below assign each failed invocation to its first observed error. A single seed can affect multiple cases.

| Cause                                                        | Invocations | Evidence                                                                                                                                                                                                                                                |
|--------------------------------------------------------------|------------:|---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| rIC3 lacks support for overflow operators                    |          32 | Both engines stopped on the same 16 seeds. The reported operators were `uaddo`, `saddo`, `umulo`, `smulo`, `usubo`, and `ssubo`. [Seed 0 engine log](runs/run-ugm_w1wi/seed-0/ic3/artifacts/checker.stderr)                                             |
| Vera's conversion to abstract BTOR rejects a parsed operator |          18 | First failures were `sra` (6), `rol` (4), `uaddo` (2), `srem` (2), `smod` (2), `sext` (1), and `smulo` (1). [Conversion code](../../vera/Btor2.v)                                                                                                       |
| Vera's parser lacks a rotate-right case                      |          16 | Parsing stopped at a `ror` node. [Seed 3 parser log](runs/run-ugm_w1wi/seed-3/self/vera.stderr)                                                                                                                                                         |
| Vera rejects a state with `init` and no `next`               |           4 | Self-tests on seeds 8, 32, 52, and 56 reached this explicit rejection. In seed 32, state 9 has an initial value and no transition equation. [Seed 32 model](runs/run-vurnxkcx/seed-32/model.btor2)                                                      |
| Vera's parser requires positive operand IDs                  |           2 | Seeds 12 and 21 use negated one-bit references (`-15` and `-17`) as `ite` conditions. [Seed 12 model](runs/run-ugm_w1wi/seed-12/model.btor2)                                                                                                            |

## Reproduction and accounting

The run used FuzzBtor2 revision `9cee77f`, Z3, and an eight-second case timeout. To replay from the repository root, set `FUZZBTOR2_UPSTREAM` to the unmodified generator executable built from that revision. Each prints a fresh run directory. The linked artifacts above are from the original local runs and are ignored by Git.

```sh
python3 benchtest/fuzz/run.py --fuzzer "$FUZZBTOR2_UPSTREAM" --seed 0 --count 32 --max-depth 4 --timeout 8
python3 benchtest/fuzz/run.py --fuzzer "$FUZZBTOR2_UPSTREAM" --seed 32 --count 32 --max-depth 1 --timeout 8
```

For the auxiliary-bit failure alone, use `--seed 36 --count 1 --max-depth 1`.

Of 192 attempted invocations, three used the seed 55 diagnostic, leaving **189 invocations on 63 models**. Those produced 12 verified certificates, seven k-induction certificate rejections, 72 tool or input errors, 74 rIC3 counterexample results, and 24 expected self-certificate property rejections. All 24 passed the three refinement obligations. [Depth-4 summary](runs/run-ugm_w1wi/summary.csv) · [Depth-1 summary](runs/run-vurnxkcx/summary.csv)
