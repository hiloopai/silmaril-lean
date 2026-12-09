# Dependency-restricted adequacy for a closed replay result

This composes [grouped replay](cerberus-bmc-boolean-replay.md) with a reusable bounded extension of [installed accessor realization](cerberus-bmc-installed-accessor.md). It changes neither the original later query nor its native capture. The selected result on the pinned live packet is the existing closed node **691**, integer equality ref **8108**.

## Computed asserted dependencies

Each accepted row records its exact asserted sources in addition to its local context. Input rows contribute the checked slot or effective tracker source. Every other row inherits the union of the supports of its **accepted** parent references, including every parent of a propositional step. `discharge-one` still requires the exact singleton local context and removes only that hypothesis; it inherits the asserted dependencies of its conflict unchanged. Support is deduplicated. The target must still have an empty local context. This neither accepts new native rules nor turns a hypothesis or theory leaf into an assertion.

`Scoped.validate_sound_on` needs `InputsOn` only for that result's computed sources. `Reflected.reflected_sound` supplies this premise from those exact original packet inputs evaluated under one existing typed valuation and a shared model realization. It does not require `InputsHold` for all queue positions. The caller still supplies proof that each of the computed reflected inputs holds; Lean evaluation of external bytes is evidence that the shape was accepted, not a proof of those inputs' truth. The older full-`InputsHold` theorem remains available.

The bounded reflector checks exact Boolean references in the decoded typed DAG. It composes interpretations for nullary Bool/Int/Loaded_Int constants, integer literals, the specified constructor on literals, its recognizer, the exact total `get_Int` field, same-sort equality, negation, conjunction, disjunction, and implication. Proof-carrying subtranslations use `Valuation` and `Valuation.field`; unsupported forms reject rather than becoming new unconstrained Boolean inputs. The theorem is local to this fragment and does not identify a replacement SMT problem with the original query.

## Pinned live result and controls

Node 691's accepted parents yield the asserted sources **167 / ref 622**, **157 / ref 536**, and **169 / ref 623**. All three reflect successfully. The separate audit sees nine of the 55 asserted leaves in the backward false-root cone: slots 2, 18, 134, 145, 155, 157, 167 and 169, and the effective tracker. The effective tracker is the Boolean constant at ref **7506**; its value is the matching `Valuation.bool` bit, not a default. It is not required by node 691. The **tracking implication** is a separate installed root, slot 1315 / ref 7572. Its payload is not covered; the first missing operation in it is the `Ptr_PNVI` null recognizer at ref 7507, followed by the provenance selector at ref 7509. `Body1.Pointer.isNull` is a candidate for the recognizer, with a checked PNVI declaration-role and operand adapter; do not use that projected recognizer model as general pointer equality.

Reuse the v4 grouped bundle and split it as in the grouped runbook. Its binary SHA-256 is `7c44727437929a3dc8ecbad49ab9f366e355ff9ceb0199dd2da64f894a8aaf99`:

```sh
lake build --wfail +tests.cerberus.BmcScopedReplay +tests.cerberus.BmcInstalledAccessor
lake env lean -DwarningAsError=true --run tools/cerberus-bmc/CheckReflectedReplay.lean \
  "$out/packet.dag" "$out/asserted.sexp" "$out/scoped.sexp" 691 157 167 169
python3 tools/cerberus-bmc/test-reflected-replay.py \
  "$out/packet.dag" "$out/asserted.sexp" "$out/scoped.sexp"
```

The live controls reject omitting any required slot even if another reflected leaf is offered, deleting the checked asserted parent of a used conjunction, and swapping the effective tracker for a different well-typed Boolean constant. The scoped unit test checks that an installed binding remains in the support both before and after local discharge.

The native observer remains the attribution boundary. The checked result depends only on the required reflected installed inputs, but it is an equality, not the actual `false` root. The rest of the false-root dependencies, full actual-model adequacy, and checked root discharge are not established. No native accessor row 687/689, solver result, or UNSAT claim is added by this cut.
