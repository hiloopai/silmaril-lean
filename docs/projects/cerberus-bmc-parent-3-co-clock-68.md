# Cerberus parent 3: proof-local co-clock expression at 68 and 71

This cut checks **native 68 and 71**, the two zero-parent `def-axiom` rows
on the [`#E_0` exclusion frontier](cerberus-bmc-parent-3-event-54-frontier.md).
Both have empty local context and empty asserted support. Their existing
`split-prop` replay does not assert the shared comparison itself, which can
be true or false depending on the co-clock valuation.

| Term | Ref | Exact ordered children |
| --- | ---: | --- |
| `co_clk!153(#E_1) : Int` | 1186 | `[667]` (installed) |
| `co_clk!153(#E_0) : Int` | 1195 | `[670]` (installed) |
| `(* -1 co_clk!153(#E_0)) : Int` | 7999 | `[272,1195]` |
| `(+ co_clk!153(#E_1) 7999) : Int` | 8000 | `[1186,7999]` |
| `(≤ 8000 0) : Bool` | 8001 | `[8000,17]` |

The native importer compares declaration and numeral identity in the
same solver invocation. The co-clock head is anchored to its installed
application in slot 377, which is **not** consumed as a premise. Lean
checks the entire `co_clk!153 : Event → Int` profile, the installed leaf
references, the two exact signed literals, and the ordered `mul`, `add`
and `le` paths. The endpoint checks that the same ref 8001 is used inside
both clauses, not merely that their denotations coincide.

The same total `Replay.Model.coClock` is applied to the shared Event
denotation at both installed leaves. `CoClock68.comparison` establishes
that ref 8001 holds exactly when `coClock 1 - coClock 0 ≤ 0` in `Int`.
The rule does not reuse the distinct `sb_rf!184` clock semantics. The
finite Event range, native model transfer, and truth of any native
arithmetic or relational assertions outside this cut remain separate.

## Open joins

68 feeds `67 ← [68,69,140]`; 71 feeds 70 on the 69 branch. Neither 67 nor
its other parents are closed here. The [row-70 cut](cerberus-bmc-parent-3-co-clock-70.md)
checks the first consumer of 71 and isolates the remaining edges at 67. The normalized clock and PNVI arithmetic
theory rows are not admitted by this term extension.

The separate branch `162 ← [163,164]` reaches the premise-free rewrite 295
via `164 → 167 → 290 → 291 → 292 → 293 → 295`. In an independent diagnostic
request for 162 after 68/71, the exporter could serialize that cone, but
Lean's row checker failed first at 295/ref 8366 (22 Boolean atoms) and did
not accept 162. The failure is a separate Boolean normalization boundary,
not a missing co-clock term or evidence for adding 162 to the replay.
The Boolean checker budgets are unchanged. A diagnostic request for 54
still fails closed even after selecting 68/71. No discharge at 54,
no checked 58/55, and no accepted 52/53/51 are claimed.

## Reproduce

Apply `tools/cerberus-bmc/typed-or-co-clock-v1.patch` after the 54-frontier
overlay and add `SILMARIL_BMC_TYPED_OR_CO_CLOCK_CUT=1` to its run. No new
solver query or replacement assertion is added. The wire appends 68 and
71 after the existing frontier; the selected goal is still 13.

The 258-row bundle SHA-256 is
`2e6858059fd27c39ccb9b727f9140358cbda6dcd6333a413326157bbeb7ed975`.
Run `python3 tools/cerberus-bmc/test-co-clock-68.py PACKET` on the split
bundle with its Event-52 sidecar. The numeric controls use unequal clock
values and opposite orientations; a correctly typed but swapped term
still fails the pinned endpoint. Other mutations fail closed on another
Int-returning head, reversed product/comparison arguments, wrong literals,
and an omitted comparison occurrence. The original proof, DAG, asserted,
installation and sidecar sections match the 54-frontier capture, and
flag-off reproduces its entire bundle.
