# Cerberus parent 3: conditional reconstruction through 95

This supplement is separate from the [checked native cut](cerberus-bmc-parent-3-pnvi-94.md).
`Pnvi95Supplement.attach` takes the checked 305-row prefix and the full
95 diagnostic as different arguments. The latter is attribution, not a
validated proof. The attachment requires identical typed terms and
prefix rows, exact ordered appended rows and term refs, and absence of
all eight supplemental rows from the validated table. It checks the
attached original slot references and complete pointer equation terms.
In particular, it does not change any scoped replay rule or accept 103
or 104.

| Result | How obtained | Supplemental support |
| --- | --- | --- |
| 102 / 1336 | checked native assertion | `[406]` |
| 103 / 8099 | reconstruct using pointer eq `[631,632]` at ref 633 | `[172]` |
| 101 / 8098 | ordered MP `[102,103]` | `[406,172]` |
| 104 / 8101 | reconstruct using pointer eq `[294,631]` at ref 634 | `[173]` |
| 100 / 8100 | ordered MP `[101,104]` | `[406,172,173]` |
| 99 / 8102 | transitivity `[100,105]` | `[406,172,173]` |
| 98 / 8103 | index-selector congruence `[99]` | `[406,172,173]` |
| 97 / 8090 | transitivity `[98,106]` | `[406,172,173]` |
| 95 / 8087 | unit resolution `[96,97]` | `[406,172,173]` |

All slots are original, and no local hypothesis is introduced. Only
103 and 104 receive additional premises, explicitly on the supplemental
side, not as native edges. `get_addr` is a function of the denoted pointer,
so each pointer equality supplies the corresponding address equality in
the same replay model. The composition then follows the native parent
order without more supplemental premises. Inputs from 96, 105, and 106
are checked with empty support. `sources97` and `sources95` compute the
ordered union from the checked entries and the two explicit attachments.
`reconstruct97` and `reconstruct95` are conditional theorems over this
union. They do not establish that the native inputs satisfy it.

## Remaining branch

This does not reach 89 or 81. At `93 ← [94,95,108]`, the first remaining
export obstruction in 108 is **109**, a zero-parent `[arith,triangle-eq]`
clause with a **GE** conclusion. The live diagnostic represents its terms
but does not export the rule. `110 ← [111,106]` serializes, but contains
another zero-parent substitution at **115**, not covered by this supplement.
Separately, `91 ← [92,93,116]` needs 116, whose first leaf 117 uses the
unrepresented `addr_max` comparison involving `3 + index(get_addr(294))`.
No joined support is assigned to 93, 89 or 81.

## Checks

Use the pinned diagnostic packet obtained by appending `select 95`
as in the 94 runbook. The full diagnostic bundle SHA-256 is
`35b9e6f97c76691564f7b4c8bd122b2eac1c0210bf18c8f6f6a03df3b91d6867`.
Run `python3 tools/cerberus-bmc/test-pnvi-95-supplement.py
DIAGNOSTIC_PACKET`. The test retains all exact terms while ending the
validated prefix just before 103. It reruns the 103/104 countermodel,
checks that the native prefix through 103 fails, and tests mutations of
attribution, equality orientation, and ordered parent edges.
