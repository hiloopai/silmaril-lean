# Cerberus parent 3: RF self-exclusion at node 311

This cut replays native `311 ← [312]` and `312 ← [313,314,343]` on the
same wire as the three reflection leaves from the
[Event-52 frontier](cerberus-bmc-parent-3-event-52-frontier.md). The native
311 cone has 39 distinct nodes. The checked row excludes Event ordinal 2
for installed ref 1022 (`rf_inv!155(#E_2)`); event constructor ref 664
and all tester uses stay in the same typed interpretation.

| Row | Exact ref | Local context | Computed asserted support |
| --- | ---: | --- | --- |
| 313 (tester reflection) | 7606 | `[]` | `[]` |
| 314 (`¬(1022 = 664)`) | 7616 | `[]` | `[396,523,402]` |
| 343 (positive tester hypothesis) | 7604 | `[(343,7604)]` | `[]` |
| 312 (false) | 114 | `[(343,7604)]` | `[396,523,402]` |
| 311 (negative tester) | 7605 | `[]` | `[396,523,402]` |

The list `[396,523,402]` is computed by the replay, not a claim that
this is a logically minimal set. The entries are restored **slots**, not
tracker or proof ordinals:

* Slot 396/ref 1317 is the `#E_2` guard assertion, used via `33 ← [34,35]`.
* Slot 402/ref 1327 is the `#E_2` EventType assertion, used via `64 ← [65,66]`.
* Slot 523/ref 1858 is the exact RF-clock implication asserted at 322.
  Its consequent 1857 is strict comparison on two occurrences of clock
  ref 1720, itself `sb_rf!184(#E_2)` on ref 664. The ordered path
  `314 ← [315,317]`, `315 ← [316,64]`, `317 ← [318,319]`, and
  `319 ← [320,33]` combines these inputs to establish the disequality.

## Reusable typed clock rules

`clock-lt-not-le` checks `<(a,b) = ¬≤(b,a)` for two exact-profile
`sb_rf!184 : Event → Int` applications, with explicit reversal of both
operand refs. `clock-le-refl` checks `≤(a,a) = true`, requiring the same
ref in both positions. Native rows 327 and 330 use these premise-free
rules. The prior Boolean replay checks the other steps, including
`326 ← [327,328]` to rewrite the strict self-comparison to false.
The truth-table cap is unchanged. A proof-local `clock-le` can refer only
to installed clock applications; the observer anchors that declaration by
live identity at the original slot 523. Lean independently checks the
complete typed head/profile and the ordered operand refs. No other
comparison heads or clock normalizations are imported by this extension.

The replay now interprets this exact clock head as one `sbRfClock`
function of the existing shared Event value. Int denotation and the
checked `<` and `≤` cases use that same clock value; no comparison bit is
assigned independently. Comparisons outside this recognized clock profile
keep their prior interpretation. This is not a native input transfer
theorem. The three installed inputs remain premises of `Event311.sound`.

## What this supplies to node 52

`Event311.clause_of_remaining` supplies the previously open 311 premise
using this replay result on the same wire. The exact three locals for
52 are unchanged; `(343,7604)` is different and has already been
removed by the accepted rule at 311. The clause is still conditional on
`m.rfInv 2 < 6`, truth of the three computed inputs of 311, and the open
54/346 exclusions under the exact locals of 52. The baseline sidecar
bytes are unchanged: its 311 predecessor record remains native
attribution, not how the replay accepts 311. Neither 52 nor 53 is accepted
as a replay row. Branches 480 and 899, node 51 and the path to 36 remain
open; there is no native-model preservation or root result.

## Reproduce

Apply `tools/cerberus-bmc/typed-or-event-self-exclusion-v1.patch` after the
node-52 overlay chain. With the same target list
`698,13,37,46,56,313,348,310,344,345,13`, additionally set
`SILMARIL_BMC_TYPED_OR_EVENT_SELF_EXCLUSION=1`. The observer requests 311
after emitting the frontier refs, preserving the sidecar and the selected
closed goal 13. No solver query is added. Split the bundle and run
`python3 tools/cerberus-bmc/test-event-311.py PACKET` with the sidecar present.

Both captures have bundle SHA-256
`af4ea079724ad61d13e7fea9f8fd141819284fb0abeec51b1438e244ba251ea6`.
Sidecar SHA-256 is unchanged from the Event-52 capture. The original DAG,
proof, asserted and installation sections are unchanged; flag-off restores
the entire baseline bundle and sidecar. The positive control replays 124
rows and finds the closed 311 endpoint. Seven negative controls reject
nonidentical clock operands, a Boolean-only reflexivity shortcut, reordered
conflict parents, a same-formula substitute local, omitted slot 523, and
selecting the open conflict as a closed goal.
