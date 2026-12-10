# A dependency-closed typed replay table

This standalone opt-in extends the [same-invocation asserted projection](cerberus-bmc-asserted-replay.md). It replays one table from the actual later query and proof, not one overlay or fixture per inference. The only rule forms are `asserted`, `and-elim`, equality symmetry, and the **oriented two-parent** case of native `trans*`. Unknown rules, theory leaves, and local hypotheses stop the native selection; the Lean decoder rejects any submitted unsupported rule. None becomes an asserted input.

## Capture and replay

Apply [typed-or-replay-table-v1.patch](../../../tools/cerberus-bmc/typed-or-replay-table-v1.patch) after `typed-or-and-elim-v1.patch` and its prerequisites. Use the asserted co-capture options and set `SILMARIL_BMC_TYPED_OR_REPLAY_TABLE=1` **instead of** the single-edge `SILMARIL_BMC_TYPED_OR_AND_ELIM` option. No additional solver check or proof lookup occurs. The ordinary v1–v3 outputs are unchanged when the new flag is unset. The v4 bundle contains the existing typed packet, native proof, asserted projection, and one dependency-ordered table:

```sh
python3 tools/cerberus-bmc/split-typed-or-proof-bundle.py \
  "$out/1/typed.dag.bundle" "$out/1/packet.dag" "$out/1/later.z3-proof" \
  "$out/1/asserted.sexp" "$out/1/replay.sexp"
lake build --wfail +tests.cerberus.BmcReplayTable +tests.cerberus.BmcAndElim +tests.cerberus.BmcAsserted
lake env lean -DwarningAsError=true --run tools/cerberus-bmc/CheckReplayTable.lean \
  "$out/1/packet.dag" "$out/1/asserted.sexp" "$out/1/replay.sexp"
```

Native selection uses actual proof AST identity for every parent and actual typed term identity for every conclusion. Wire ordinals are local to the retained proof. The term extension contains only fresh Boolean equality wrappers over two pre-existing, same-sort operands. The Lean checker independently enforces typed endpoints, exact parent and conclusion references, fresh proof ordinals in range, dependency order, and orientation. A parent in a later row is not available even if its numeric ordinal is smaller. The equality midpoint must be the **same reference**. The source of any asserted row must be one checked installed queue slot or the effective tracking literal in the bundled asserted projection. The native observer is the attribution boundary. Lean validates semantic replay of the submitted typed table under its shared interpretation: it does not match submitted rows against the raw proof text or yet identify the shared interpretation with the existing SMT evaluator.

One evaluator gives Boolean constants, conjunction, disjunction, negation, implication, and Boolean equality their usual semantics. For non-Boolean equality both exact operands use the same sorted denotation map, and equality compares those denotations; the evaluator cannot choose a separate Boolean bit for each equality expression. Other complete typed terms share an interpretation (not a proof assumption). `Replay.validate_sound` proves by induction over accepted rows that under the same installed-input and tracker assumptions **every accepted conclusion holds**. It proves no datatype congruence, discharge or extra equality premise. Actual packet acceptance uses the Lean evaluator, not kernel reduction of the external bytes.

## Observed closure and boundary

The live table has **64 rows**: 55 asserted, one `and-elim`, five `symm`, and three `trans-two`, with eight new equality wrappers. The subset 704 → 703 → 702, then 690 + 702 → 701, uses these exact references:

| Proof ordinal | Rule | Typed conclusion |
|---|---|---|
| 704 | asserted slot 157 | conjunction 536 |
| 703 | second conjunct of 704 | 535: `492 = 534` |
| 702 | symmetry of 703 | 7574: `534 = 492` |
| 690 | asserted slot 169 | 623: `602 = 534` |
| 701 | ordered chain 690, 702 | 7575: `602 = 492` |

The operands are `Loaded_Int` terms. Two same-input replays reproduced bundle SHA-256 `aed79626ff8cbe086f27d0908277b5030516ba437cffa0656fa7e4c34e8de23b` and table SHA-256 `b3c176f39e500c4032cca8a7444cfe1ef1fe257b52cc7cfe9b8cf88ff4ff5c6d`. Actual-table controls reject another checked and same-sort asserted equality as the wrong parent, a forward parent, a reused ordinal, an ill-typed equality operand, a reverse equality conclusion, reversed parents in the oriented chain, and attempting to import a derived equality as an assertion.

The unscoped profile stops on this path at node 700 (`monotonicity` for the actual `specified_Int` recognizer, parent 701). The [scoped extension](cerberus-bmc-scoped-replay.md) checks that edge and the explicit local discharge through node 698, but not the proof root or an UNSAT result.
