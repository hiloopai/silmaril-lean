# Cerberus parent 3: the 94/96 arithmetic leaves and 105/107 addresses

The [82 cut](cerberus-bmc-parent-3-pnvi-82.md) closed one parent of 81.
On its other parent, 89, this cut checks native 94, 96, 105, 107 and
106. It does not check 95, 97, or the join at 89.

## One address interpretation

The exporter uses the actual installed pointer ref 294 (`?_483!71` from
slot 173). It builds `get_addr(294)` at ref 8080 using the installed
`Ptr_PNVI` selector declaration at ref 1338 (slot 407), then uses the
installed `Addr_PNVI` index selector at ref 1356 (slot 413) to reach
8081. Declaration and operand equality are checked in the live
invocation. The endpoint checks both ordered anchors and the exact
nullary pointer declaration; the earlier typed decoder also checks the
datatype profiles. `get_addr` uses `Replay.pnviDenote` for its operand,
returning the allocated address or the model's fixed off-constructor
address for the null or function case. Address equality and the index
selector read the same `pnviAddrDenote`. This is a replay semantics, not
an adequacy or transfer theorem for the native interpretation.

| Row / ref | Check | Parents |
| --- | --- | --- |
| 94 / 8089 | `¬(x-p ≥ 0) ∨ ¬(y-p ≤ 0) ∨ x-y ≥ 0` | `[]` |
| 96 / 8092 | `¬(y=p) ∨ y-p ≤ 0` | `[]` |
| 105 / 8094 | address reconstruction, `a = addr(index(a))` | `[]` |
| 107 / 8096 | `i = index(addr(i))` | `[]` |
| 106 / 8097 | symmetry | `[107]` |

Here `x`, `y`, `p` are the indices at 1478, 1488 and 8081 in order.
The original annotation does not justify a Lean row: the arithmetic
uses integer order in one valuation, and the datatype leaves use the
exact constructor and accessor interpretation. The new rows have
empty local contexts and computed asserted support `[]`. Declaration
anchors do not contribute the truth of any assertion. The earlier
asserted frontier remains unchanged, including row 102 at slot 406.

## Why 95 still fails

A diagnostic that appends `select 95` serializes the exact native cone
but the Lean prefix fails at **103/ref 8099**, before 104 or 98. The
prefix ending just before it passes. 103 is a zero-parent `rewrite` from
`addr(E0) = get_addr(ptr(1,base))` to `addr(E0) = get_addr(_509_511!72)`.
104 then substitutes `?_483!71` for `_509_511!72`, also with no parents.
Neither rewrite is valid for an arbitrary replay model, even with the
truth of row 102. For example, assign addresses 0 to `addr(E0)` and
`base`, address 1 to the allocated value of `_509_511!72`, and a null
value with address 0 to `?_483!71`. Then 102 is true and both Boolean
rewrite equalities are false. `CheckPnvi103Boundary.lean` proves these
facts and checks the exact terms against the diagnostic prefix; this
model intentionally does not satisfy the separate pointer equations at
slots 172 and 173 and is not a native model.

This calls for attribution of native substitution dependencies before
adding checked support for either rewrite. The installed slots are not
new proof parents by inspection. No proof of 97, 95, 89, 81, 69, 67,
54, or the separate 162/295 branch is claimed.

## Reproduce

Apply `tools/cerberus-bmc/typed-or-pnvi-94-v1.patch` after the 82
cut's overlay and enable `SILMARIL_BMC_TYPED_OR_PNVI_94=1` on the same
invocation with goal 13. Run `python3 tools/cerberus-bmc/test-pnvi-94.py
PACKET` on its split bundle and sidecar. The 305-row bundle SHA-256 is
`270f19189dcb74e370c7c7d0c7f8bc7aee95b8610bcd1d13b793a8339a68c456`.
The flag-off bundle and all non-table sections match the 82 cut.
For the diagnostic only, append `select 95` to the scratch exporter
and retain the full terms but truncate the rows just before 103 for
`CheckPnvi103Boundary.lean DAG ASSERTED PREFIX_TABLE`.
