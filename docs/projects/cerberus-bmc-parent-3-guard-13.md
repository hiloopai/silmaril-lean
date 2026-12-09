# The slot-130 guarded rewrite in the native parent-3 cone

The pinned native graph contains the path `3 → 4 → 6 → 7 → 8 → 9 → 10 → 12 → 13`.
This cut checks the native 13 slice: asserted row 14, rewrite 15, and their
ordered use at 13. The observer attributes the path; Lean does not replay
the intervening edges from 13 back to 3.

Use the same v4 overlay chain as the [1271 runbook](cerberus-bmc-loaded-coverage-1271.md)
with the opt-in PNVI, accessor and loaded-coverage cut flags **unset**.
Select `SILMARIL_BMC_TYPED_OR_REPLAY_TABLE=1` and
`SILMARIL_BMC_TYPED_OR_SCOPED_TARGET=698,13`. No new native overlay or solver
check is needed. The 698 prefix sets up the existing scoped/propositional
capture modes; it is not a dependency of 13. Split the packet and run
`python3 tools/cerberus-bmc/test-guard-13.py PATH_TO_SPLIT_PACKET`.

The checker verifies the original ordered operand path, the proof-only
expression's wiring, and the exact row order and parent references in the
wire passed to scoped replay:

| Node | Meaning and checked dependency |
| --- | --- |
| 14 / ref 411 | Exact installed slot **130**: `¬ g ∨ (p = q ∧ l = specified_Int(23))` |
| 15 / ref 7591 | Premise-free Boolean rewrite from ref 411 to ref 7590 |
| 13 / ref 7590 | `¬ g ∨ ¬(¬(p = q) ∨ ¬(l = specified_Int(23)))`, from **[14,15]** |

The ordered inputs are guard **298**, pointers **406/294**, loaded operand
**364**, and specified constructor **408** applied to literal **221**. The
shared `Replay.Model` interprets both typed equalities (including integer 23);
ref 294 is the same `aliasTerm` as in the 1281 binding. No independent truth
bits replace the equalities. Row 13 is closed, with computed support exactly
**`[slot 130]`**. `Guard13.sound` requires truth of that one source in the
shared interpretation; neither the guard alone nor slot 130's truth is
inferred from an actual later-query model. `Guard13.when_guard` gives the
negative-disjunction result if the guard is independently available. It
is not replay of the native proof of that guard or of node 12.

## Remaining edges

This table records the original proof's dependency order (child → ordered
parents). Outside rows 13–15, it is an inventory, not newly checked support.

| Child | Ordered parents | Remaining work |
| --- | --- | --- |
| 3 | `[4]` | Check conflict and exact discharge |
| 4 | `[5,6]` | Check local null-test hypothesis 5 and conflict with 6 |
| 6 | `[7,1270]` | Check both parents and the MP |
| 7 | `[8,1018]` | Both branches and their transitivity |
| 8 | `[9]` | Null recognizer congruence |
| 9 | `[10]` | Symmetry of the pointer equality |
| 10 | `[11,12]` | Check the Boolean axiom and unit step |
| 12 | `[13,16]` | 13 checked here; 16 and their unit step remain |
| 13 | `[14,15]` | This cut checks both ordered parents |
| 16 | `[17]` | Check the guard-producing conflict and discharge |
| 1018 | `[1019]` | Check the separate branch that establishes the null test |
| 1270 | `[]` | Check the premise-free rewrite |

For **2 ← [3,1271,1280]**, 1271 and 1280 are checked separately;
3 and the inference at 2 remain open. For **0 ← [1,2,1281]**, 1281 is
checked conditionally, 1 has only the earlier projected inversion result,
and neither 2 nor the false-root inference is checked. Native input
transfer and the 55-leaf diagnostic inventory are not upgraded here.

Controls change the same-sort pointer or specified integer, reverse the
accepted parents, offer a propositionally valid one-parent shortcut instead
of the observed two-parent step, or remove the asserted row.
