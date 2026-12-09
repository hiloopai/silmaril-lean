# Cerberus parent 3: the scoped guard at node 37

The next unit step towards parent 3 is `12 ← [13,16]`. Node 16 is not an
assertion of the guard: it is a `lemma` over `17`, which resolves `18` with
`36` to false under a local hypothesis. In the pinned native proof, 16 has
1,002 distinct reachable nodes (including itself), 46 asserted leaves and 67
`th-lemma` nodes. These are diagnostic counts, not checked support. Requesting
16 from the scoped observer with this overlay still fails closed with
`requested scoped replay target has unsupported parents (ordinal 16)`.

## Checked slice

The two cuts share one wire and one `Replay.Model`. `Guard37.link` reuses
`Guard13.link` on that wire. Ref 298 is the Boolean guard used at 13, on the
right of installed slot 397/ref 1318, and beneath the negation at ref 359.
Ref 1172 is distinct: it is `guard!162` applied to exact Event constructor
ref 661 (`#E_3`, ordinal 3). The checker pins the head/profile and the argument
ref. It makes no Event datatype or guard congruence claim beyond the formula
it checks, and assumes truth of the original slot in this replay model.

| Node | Ref | Exact ordered parents | Local context | Computed support |
| --- | --- | --- | --- | --- |
| 40 (asserted) | 1318 | `[]` | `[]` | `[slot 397]` |
| 39 (def-axiom) | 7594 | `[]` | `[]` | `[]` |
| 38 (unit-resolution) | 7595 | `[39,40]` | `[]` | `[slot 397]` |
| 41 (hypothesis) | 359 | `[]` | `[(41,359)]` | `[]` |
| 37 (unit-resolution) | 7592 | `[38,41]` | `[(41,359)]` | `[slot 397]` |

The result at 37 is `¬guard!162(#E_3)`, not the positive guard at 16. The
packet still selects the closed result at 13 (support `[slot 130]`).
`Scoped.validate_row` obtains the computed row's soundness on that same
validated table, exposing its local assumptions and installed support.
`Guard37.sound` uses it without discharging or substituting the local.

## Remaining edges

The other half of `36 ← [37,42]` is open: `42 ← [43]`, `43 ← [44]`,
`44 ← [45]`, `45 ← [46,51]`. This path needs the exact Event equality and
guard congruence. The sibling `18 ← [19,20]` is also open, including the
`20 ← [21,33]` path (no proof from that sibling is used here). Thus
`17 ← [18,36]`, `16 ← [17]` (including discharge of `(41,359)`), and
`12 ← [13,16]` are still unchecked. Above 12 the edges in the
[node-13 runbook](cerberus-bmc-parent-3-guard-13.md) are unchanged. There is
no checked parent 3, parent 2, false root, or native input transfer.

## Reproduce

Use the pinned writable-global capture from the node-13 runbook and apply
`tools/cerberus-bmc/typed-or-local-guard-v1.patch` on the same v4 overlay
chain. Keep PNVI, accessor and loaded-coverage cuts unset. Set
`SILMARIL_BMC_TYPED_OR_REPLAY_TABLE=1`,
`SILMARIL_BMC_TYPED_OR_LOCAL_GUARD_CUT=1` and
`SILMARIL_BMC_TYPED_OR_SCOPED_TARGET=698,13,37,13`. The first 13 preserves
its packet-local ref allocation; the final 13 selects the closed goal.
698 sets capture modes and is not a dependency of 13 or 37. The new flag
only emits hypothesis 41 after matching its live operand against slot 397's
right-hand side with AST identity in the same invocation.

Split the bundle and run `python3 tools/cerberus-bmc/test-guard-37.py PACKET`.
The two review captures have bundle SHA-256
`7a8e4bfccfc3d223d8ed73a7bb30e18622889221c1e95e663c1d58d800b66be2`.
The original DAG, proof, asserted and installation sections are unchanged.
With the flag unset and original target `698,13`, the node-13 bundle is
unchanged. The test rejects a different same-sort Event argument, changed
unit parent order, same-formula hypothesis at a wrong ordinal, skipping
node 38, and selecting the still-open row 37 as a closed goal.
