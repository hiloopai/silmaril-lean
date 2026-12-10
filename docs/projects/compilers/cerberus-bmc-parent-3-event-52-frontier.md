# Cerberus parent 3: the finite Event premise at 52

This cut supplies a semantic bridge for native `52 ← [53]` and
`53 ← [54,310,311,344,345,346]` without installing either row as accepted.
It adds three **accepted** native tester-reflection leaves (56, 313, 348)
and the exact scoped local hypotheses 310, 344 and 345. It leaves the
exclusion lemmas 54, 311 and 346 open.

## Live linkage and checked evidence

A new opt-in sidecar records native attribution from the same invocation.
The observer checks the exact `lemma` at 52, `th-lemma datatype` at 53,
ordered native parents, and each parent's `lemma` or `hypothesis` role. It
compares the live operand ASTs, verifies the six Event tester declarations
in constructor order, and checks that the three clause children are the
same test ASTs at ordinals 1, 3 and 4. The tester refs and negations are
emitted in the same scoped wire's typed term table. At 52 the clause is
ref 7614, with ordered children `[7610,7596,7612]`; at 53 the conclusion is
false at ref 114. `Event52.link` checks the pinned sidecar, all operand refs,
exact meanings and accepted entries, and rejects an accepted wire row for
52, 53 or 54. In this baseline capture 311 and 346 are also open.
[Later replay](cerberus-bmc-parent-3-event-346.md) closes both independently
on an extended wire with the same sidecar. The sidecar is not a proof
certificate for any of these rows.

| Event ordinal | Tester ref | Negation ref | Native predecessor of 53 | Checked reflection leaf |
| ---: | ---: | ---: | --- | --- |
| 0 | 7601 | 7602 | `54 ← [55]`, open | 56/ref 7603 |
| 1 | 7610 | 7611 | exact local `(310,7611)` | — |
| 2 | 7604 | 7605 | `311 ← [312]`, open | 313/ref 7606 |
| 3 | 7596 | 7597 | exact local `(344,7597)` | — |
| 4 | 7612 | 7613 | exact local `(345,7613)` | — |
| 5 | 7607 | 7608 | `346 ← [347]`, open | 348/ref 7609 |

All testers use installed ref 1022 (`rf_inv!155(#E_2)`, with ref 664
as its argument). The existing Event schema checks cover the three new
reflection leaves. The prior 13/37/46 checks use the same 89-row wire.
The three new leaves are closed with computed support `[]`; the local
rows carry only their own exact local pair. No asserted support is
inferred for 52 or 53 from this slice.

## Semantic boundary

`Event52.InRange m` is the premise that the shared value of ref 1022 is
less than 6. `range_iff` identifies it with `m.rfInv 2 < 6`. Constructor,
RF-inverse, equality, tester, and guard interpretation remain those of the
single `Replay.Model`. This does not make the unrestricted `Nat` carrier
exhaustive. The checker includes a Lean control in which `rfInv` returns 6,
so `InRange` fails. No native evaluator transfer or range proof is assumed.

`FrontierHolds` requires each of the three open negatives **under** the
explicit local context `[(310,7611),(344,7597),(345,7613)]`. This is a
semantic premise, not an inferred context or accepted support for those
parents. `conflict_of_frontier` uses all six negatives and the finite range
at the common operand. `clause_of_frontier` discharges exactly the three
local pairs by proving that falsity of the ordered clause supplies those
three local assumptions. Neither theorem drops the range or frontier
premises. Any other support or context needed to prove an open predecessor
still has to be discharged or supplied by that predecessor's replay.

Next, `55 ← [56,57,58]` needs the local tester at 57 and the actual exclusion
at 58; `312 ← [313,314,343]` and `347 ← [348,349,479]` similarly still need
their remaining parents and then their exact closures 311 and 346. All three
predecessors are needed before selecting 52 as an accepted replay result.
The independent exclusions at 480 (`Loaded_Int`-guarded `ite`) and 899
(reverse Event equality and typed clock comparisons), the unit step at 51,
and the path through 45/44/43/42/36 remain open. See the
[Boolean congruence runbook](cerberus-bmc-parent-3-boolean-congruence.md)
for their typed ref inventory.

## Reproduce

Use the node-46 capture, add `tools/cerberus-bmc/typed-or-event-coverage-v1.patch`
after the prior overlays, and leave the Boolean congruence flag off. Enable
`SILMARIL_BMC_TYPED_OR_EVENT_COVERAGE=1` in addition to node 46's flags, with
target `698,13,37,46,56,313,348,310,344,345,13`. Split the bundle and retain
`typed.dag.event-coverage` beside it. Run
`python3 tools/cerberus-bmc/test-event-52-frontier.py PACKET`.

Bundle SHA-256: `2d65b9e33fd0e4767a3675c711005085203214f9fc02fd0eecd7bd8fd3b6eb8e`.
Sidecar SHA-256: `98867c8791f49e5289aa34140e7d035dfd29cd3108f77cfc849d8d98b1339670`.
Both captures agree; the original proof, DAG, assertions, and installation
are unchanged. The flag-off node-46 run emits no sidecar and reproduces
its bundle. Requesting 52 as a scoped replay target still rejects unsupported
parents. No extra solver call is made.
