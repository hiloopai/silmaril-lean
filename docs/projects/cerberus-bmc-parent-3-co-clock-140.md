# Cerberus parent 3: strict co-clock normalization and native node 140

The prior [row-70 cut](cerberus-bmc-parent-3-co-clock-70.md) isolated
rewrite 146 as the first Lean rejection on the 140 branch. This cut proves
and uses the equivalence

```
coClock(a) < coClock(b)  ↔  ¬(coClock(b) - coClock(a) ≤ 0)
```

in `Int`, under the same `Replay.Model.coClock` on the shared Event
interpretation. `CoClock140.strict_iff` is independent of the Event values
at this site: it applies to every pair of operands of the exact
`co_clk!153 : Event → Int` profile. The normalized term retains the native
`add`/`mul` shape with the subtrahend multiplied by literal `-1`, compared
against literal `0`. The other clock head (`sb_rf!184`) is not rewritten.

The typed Boolean reifier quotes a strict comparison at that exact
profile as the negation of its ordered normalized comparison. The quote
proof establishes truth equivalence in the same valuation. It does not
identify two refs, add a proof row, use an independent Boolean input, or
increase the replay budgets. The existing `split-prop` rule can thus check
146 as the original premise-free Boolean rewrite in context.

## Checked joins

At this site ref **5808** is installed `<` on ordered `[1195,1186]`
(`#E_0`, `#E_1`). Ref **8015** is `not [8001]`, and 8001 still uses the
same subtraction on `[1186,1195]` as rows 68, 71, and 70. Row **146**/ref
8018 is equality of the original and normalized modification-order
equations, `[5811,8017]`, and has no locals or asserted sources.

| Node | Native parents or role | Ref | Computed asserted support |
| --- | --- | ---: | --- |
| 145 | asserted modification-order equation | 5811 | `[slot 1002]` |
| 146 | rewrite | 8018 | `[]` |
| 144 | `[145,146]` | 8017 | `[slot 1002]` |
| 141 | `[142,158]` | 8036 | `[slot 1002]` |
| 159 | `[160,157]` | 8039 | `[]` |
| 140 | `[141,159]` | 8026 | `[slot 1002]` |

All these contexts are empty; row 140 discharges nothing. The endpoint
checks all ordered rows of the branch, including the intervening native
congruence, transitivity, and modus ponens steps. The result is the
negative Boolean equation at 8026, not a standalone assertion that the
strict comparison holds. `CoClock140.sound` needs slot 1002; the four
inputs of row 70 are not dependencies of row 140 simply because they are
checked in the same capture.

## Remaining boundaries

`67 ← [68,69,140]` still needs 69, which in turn needs both **81** (PNVI
address comparisons) and **131** (co-clock arithmetic) in addition to 70.
A diagnostic request for 67 after selecting 140 still fails closed in
the exporter. Rewrite **295** is on the independent **162** branch and is
not used here. This cut does not establish 54, finite Event range, or
native-input transfer. The Event sidecar supplies no acceptance of 52 or
53.

## Reproduce

Apply `tools/cerberus-bmc/typed-or-co-clock-140-v1.patch` after the row-70
overlay. Add `SILMARIL_BMC_TYPED_OR_CO_CLOCK_140=1` to the same invocation;
it selects 140 after 70 with the closed goal still 13. Run
`python3 tools/cerberus-bmc/test-co-clock-140.py PACKET` on the split
bundle with its attribution sidecar.

The 286-row bundle SHA-256 is
`99c235eab7789223f3f3faa1c18641d78ec09241b4ca957c73f10cd5b346433d`.
The original DAG, proof, asserted, installation and sidecar sections match
row 70, and flag-off reproduces its full bundle. Numeric examples check
both strict orientations. The mutation tests reject a missing negation,
swapped operands on either comparison, a non-strict original comparator,
wrong multiplier or threshold literals, reordering the native 140 join,
and omitting slot 1002.
