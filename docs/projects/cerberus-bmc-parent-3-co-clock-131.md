# Cerberus parent 3: native co-clock join 131

This extends the [sign-clause cut](cerberus-bmc-parent-3-co-clock-132.md)
to the exact nine-row native subcone of 131. All rows have empty local
contexts; neither 131 nor its inputs discharge a local.

| Row / ref | Native role and ordered parents | Computed support |
| --- | --- | --- |
| 134 / 1284 | asserted `coClock(E1) > 0` | `[377]` |
| 139 / 1283 | asserted `coClock(E0) = 0` | `[376]` |
| 138 / 7573 | symmetry `[139]` | `[376]` |
| 132 / 8043 | zero-parent sign clause | `[]` |
| 135 / 8045 | rewrite `coClock(E1) > 0` to `¬(coClock(E1) ≤ 0)` | `[]` |
| 133 / 8044 | modus ponens `[134,135]` | `[377]` |
| 137 / 8047 | zero-parent `triangle-eq` | `[]` |
| 136 / 8041 | unit resolution `[137,138]` | `[376]` |
| 131 / 8015 | unit resolution `[132,133,136]` | `[376,377]` |

Here supports are original assertion slots. The typed clause of **137**
is `or [8046,8041]`, with 8046 the negation of ref 7573 (`0 =
coClock(E0)`, in that order), and 8041 `coClock(E0) ≤ 0`. Lean proves
the clause by integer order and equality, not by the native theory
tag. **135** compares the installed `gt [1186,17]` with `not [8040]`,
where 8040 is `le [1186,17]`; the checker proves the ordered integer
complement in the same model. Ref 17 is the installed literal zero;
1186 and 1195 are the two applications of the exact installed
`co_clk!153 : Event → Int` head. Export validates the native roles and
ordered expressions using live AST equality. The checker separately
validates the typed schemas, then replays the existing MP and bounded
Boolean rules with the original ordered parent edges.

`CoClock131.sound` yields `not [8001]` conditional on `[376,377]` in
one shared replay model. It does not show that the original solver
inputs transfer to that model. Nothing here checks 81, 69, 67, 54, or
the independent 162/295 branch.

## Reproduce

Apply `tools/cerberus-bmc/typed-or-co-clock-131-v1.patch` after the 132
overlay and set `SILMARIL_BMC_TYPED_OR_CO_CLOCK_131=1` on the same
invocation; selected goal remains 13. Run
`python3 tools/cerberus-bmc/test-co-clock-131.py PACKET` with the split
bundle and its attribution sidecar. The 292-row bundle SHA-256 is
`90270538104f5b7ca4d98b3ecf433b1917cc0cbaf06c7cc297cf5efb2602aa76`.
Controls cover equality orientation, polarity, clock heads, literals,
missing asserted rows, and reordering the native MP and joins.
