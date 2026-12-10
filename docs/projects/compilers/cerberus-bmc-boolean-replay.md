# Grouped Boolean replay of the later tracked query

This extends the [scoped dependency table](cerberus-bmc-scoped-replay.md) without changing the query, the observer defaults, or the proof lookup. Apply [typed-or-boolean-replay-v1.patch](../../../tools/cerberus-bmc/typed-or-boolean-replay-v1.patch) after its overlay. Use the same pinned reader and v4 capture options, with:

```sh
export SILMARIL_BMC_TYPED_OR_SCOPED_TARGET=$(paste -sd , tools/cerberus-bmc/global-reader-boolean-targets.txt)
```

The first ordinal selects the scoped starting cone (698), the rest request grouped dependencies, and the last selects the closed result (691). These are ordinals of the captured proof, not AST IDs. The observer follows each exact live parent edge and serializes ordered refs with the same proof, DAG and asserted sections. The selector list is not evidence. Unsupported term/signature shapes stop selection; unsupported semantic steps fail in Lean. The singleton option still gives the 698 bundle.

Split the v4 bundle using `split-typed-or-proof-bundle.py` as in the scoped runbook, then run:

```sh
lake build --wfail +tests.cerberus.BmcScopedReplay +tests.cerberus.BmcReplayTable
python3 tools/cerberus-bmc/test-boolean-replay.py "$out/packet.dag" "$out/asserted.sexp" "$out/scoped.sexp"
```

## What the checker accepts

The checker looks up every parent by exact earlier table ordinal and resolves the parent's exact typed Boolean reference. The conclusion is resolved the same way. Reification interprets supported nested connectives (`not`, `and`, `or`, implication, and Boolean equality). A syntactically opaque Boolean atom denotes its **complete sorted term** under `Replay.eval`, not a fresh Boolean for each occurrence. For instance, both uses of the same non-Boolean equality share its operand-denotation semantics. A quotation carries a Lean proof of agreement for every replay model. The truth table checks universal implication from the complete list of quoted parents (at most 12 distinct atoms); an empty premise list must yield a tautology. This bounded checker uses the existing table invariant and inherits the union of the checked parent contexts. The result selector still requires an empty context. No new global theory inputs are admitted. Non-Boolean children in Boolean wrappers, unsupported proofs, or unsupported conclusions are not silently treated as results.

Two live captures reproduced bundle SHA-256 `7c44727437929a3dc8ecbad49ab9f366e355ff9ceb0199dd2da64f894a8aaf99` and table SHA-256 `3db851e8878f521bf76b5219e79a3a79604343db136baae1c3007ae7897881b4`. Lean accepted **319 rows** (the prior 72, 246 propositional, and sorted symmetry 691). The branch 697 → 695 → 694 → 692 reuses installed premise 696, closed recognizer 698, and checked Boolean clause 693 to obtain `n_457_513!74 = get_Int(l)` at ref 620. Node 691 reverses it via the existing sorted equality checker (ref 8108). Controls substitute a different atom, remove or change a unit premise, pass a non-Boolean child, use the wrong symmetry conclusion, and try to select a propagated copy of local 708 as closed. Native provenance is distinct from Lean replay; the Lean theorem does not parse or authenticate native proof text.

## Actual false-root inventory

Native root 0 is `unit-resolution [1,2,1281] ⇒ false`; its cone contains all **1,286** proof nodes. The 319-row table leaves **967** native rows outside the checked slice: 213 unit resolutions, 121 rewrites, 101 monotonicities, 90 `mp`, 58 definitional clauses, 97 theory lemmas, 57 `trans`, 69 `trans*`, 67 symmetries, 47 hypotheses, and 31 discharges (plus 16 other rows). The 698 starting slice accounted for 72, including two local-context rows. The grouped extension adds no theory lemmas or scoped discharges, so all **97 remaining theory lemmas** are still outside this slice:

| Theory parameter | Unchecked | Native conclusions/examples |
|---|---:|---|
| `datatype` | 43 | 17 equalities, 12 `false`, 11 binary disjunctions, three recognizers. Includes PNVI inversion 1, event-enum inversion 48, accessor reduction 687, and PNVI constructor conflict 1282. |
| `arith,triangle-eq` | 31 | Binary comparison/equality clauses. |
| `arith,farkas,1,1` | 8 | Binary arithmetic clauses with coefficients, e.g. bound weakening at 711. |
| `arith` (no further parameters) | 15 | Two conflicts, nine ternary, two four-literal, two five-literal clauses. |

The next consumers of 691/692 include equality chains 686/676. Their unsupported dependencies include exact `get_Int` congruence (689, with parent 690) and constructor accessor reduction 687. One additional Boolean candidate, 600, fails this profile because its Boolean `ite` is opaque to `Replay.eval`; it is not included in the 319 rows. Other unsupported rewrites include integer comparison complement (135 and 327), arithmetic normalization under PNVI address terms (127), and loading through typed datatype-selector/array operations (28–32). The root still requires branch 2 and the PNVI disequality branch 1281, which discharges a local constructor equality only after checking its contradiction. The numbers do not count a shape-only match as a checked rule.

## Boundary before actual-query UNSAT

1. **Installed input adequacy:** under the same-invocation attribution relation, every model of the actual ordered restored queue, tracking implication, and effective tracker literal must induce one replay model satisfying `InputsHold`. Prove term agreement compositionally: identify declarations by typed roles/ordinals and argument refs, use the same function interpretation at every application, and preserve equality per sort. Prove that every installed source follows in that interpretation. Existing typed SMT `Loaded` evaluator agreement is local; arrays, the full PNVI domains, and mixed UF/datatype terms still need explicit semantic adapters. A different encoded query or an external validator result is not this theorem.
2. **Closed false replay:** validate all dependencies of the actual false root, including every theory inference and scoped discharge, and derive its typed false reference with no local context. Then combine that theorem with input adequacy. The table here proves a non-false equality, not a refutation.

For the bridge near 691, the first mixed operation needing a compositional interpretation is `get_Int : Loaded_Int → Int`, checked by exact accessor role. Reuse `GuardBinding.Semantics.Valuation.field`: `specified z` returns `z`; the unspecified case uses one fixed interpretation for each payload, not a chosen SAT value or an unconstrained result per application. Prove agreement under operand realization, then extend the same approach to the next unsupported PNVI constructor or array operation; do not default the entire mixed signature. `Logic.Smt.Euf.checkEquality_sound` is a candidate for the pure same-sort congruence fragment once operation and term identity are reflected into its typed signature. `Logic.Smt.DPLLT.Arith.Certificate.check_sound` is a candidate for exact normalized integer rows (including coefficient-based contradictions); its row/atom bridge must precede reuse. The existing Alethe refutation checker is an alternative only with a verified supported-fragment/export bridge to these same inputs. No such certificate or full model bridge is asserted here.
