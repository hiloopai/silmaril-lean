# Cerberus parent 3: where the Event-0 exclusion stops

Native 54 is `54 ← [55]`, with `55 ← [56,57,58]` and
`58 ← [59,67,162]` in that order. The [Event-5 replay](cerberus-bmc-parent-3-event-346.md)
wire already checks reflection leaf 56. This cut additionally checks the
exact open hypothesis 57 and the first parent of 58:

| Row | Conclusion ref | Local context | Computed asserted support |
| --- | ---: | --- | --- |
| 56 | 7603 | `[]` | `[]` |
| 57 (positive `#E_0` tester on 1022) | 7601 | `[(57,7601)]` | `[]` |
| 59 (`[60,61,64]`) | 7998 | `[]` | `[slot 394, slot 402]` |

Row 59 is still a clause, not the disequality at 58. Slot 394 is the
`#E_0` guard via 62/ref 1315; slot 402 is the `#E_2` EventType assertion via
66/ref 1327. `Event54Frontier.sound59` retains both inputs. The wire
selects closed goal 13 and does not discharge `(57,7601)`. No support is
assigned to 58, 55 or 54.

## The nearest typed blocker on the 67 branch

This section describes the baseline frontier capture. The
[co-clock cut](cerberus-bmc-parent-3-co-clock-68.md) subsequently imports
this exact expression and checks 68/71 without closing their consumers.

`67 ← [68,69,140]` needs **premise-free node 68**. It is a `def-axiom`
clause `[A = mo, A, mo]`, where `mo` is installed ref 2129, applied to
Event refs `[670,667]`. The exporter refuses node 68 before the Boolean
checker: `A` contains a proof-local normalized arithmetic atom with
this exact structure (refs at the installed leaves):

```
le(add(co_clk!153(#E_1) @1186, mul(-1 @272, co_clk!153(#E_0) @1195)), 0 @17)
```

Both clock leaves use the exact `co_clk!153 : Event → Int` declaration,
with arguments 667 and 670 respectively. `add` and `mul` have Int
operands and result; `le` has two Int operands and Boolean result. The
composite is not installed, and the scoped importer has no rule for its
proof-local profile. `clock-le` checks only the exact `sb_rf!184` profile
with two installed clock applications; it cannot encode this expression.
The same normalized form blocks leaf 71 on the 69 subbranch. The minimal
step on this branch is to represent this typed expression while sharing
its value across occurrences, then try the existing Boolean rule on the
original zero-parent 68/71 clauses. Increasing the Boolean branch budget
or treating the arithmetic occurrence as a fresh independent bit does not
address this boundary.

This is a minimal dependency (68 has no parents), not the only blocker:
67 also needs the arithmetic and PNVI address/selector subproofs under
69 and 140. In an exploratory attempt, the exporter could assemble the
separate 162 branch, but Lean rejected its row 295 rewrite before the
join. No accepted 162 is claimed. The direct request for 54 still fails
closed, without exporting a substitute proof.

The explicit finite premise `m.rfInv 2 < 6` in the node-52 bridge is
unchanged. The [finite-interpretation plan](cerberus-bmc-parent-3-event-346.md#remaining-premises-and-finite-interpretation)
still requires interpretation agreement at the exact ref 1022; neither
this cut nor the sidecar establishes it. Nodes 52, 53 and 51 are not
replayed. There is no native input transfer or root result.

## Reproduce

Apply `tools/cerberus-bmc/typed-or-event-54-frontier-v1.patch` after the
346 overlay and use its run configuration, setting
`SILMARIL_BMC_TYPED_OR_EVENT_OTHER_EXCLUSION=54-frontier` instead of `346`.
The mode selects 346, then 57 and 59, without an extra solver query.
Run `python3 tools/cerberus-bmc/test-event-54-frontier.py PACKET` on the
split bundle with its Event-52 sidecar. The 256-row bundle SHA-256 is
`a90b1369368a12402a6110f9bc440b11def654fe5dcaa102f15bbc8b091f0867`.
The original proof, typed DAG, asserted projection, installation and
sidecar match 346, and choosing `346` reproduces that full bundle.
The controls reject changing the hypothesis ordinal or tester, selecting
the local as goal, reordering the clause premises, dropping slot 394,
and substituting a conflict in the sidecar. Setting the exclusion target
to `54` still reports unsupported parents.
