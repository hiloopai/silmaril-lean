# Cerberus parent 3: PNVI location implication 82

Row 69 needs `[70,81,131]`. The [co-clock cut](cerberus-bmc-parent-3-co-clock-131.md)
checks 131. Row 81 still needs both `[82,89]`; this cut checks 82 only.

## Exact normalization for 87

The `get_index_pnvi` accessor is the exact `Addr_PNVI` field at `(0,0)`.
It now denotes the integer of the same PNVI address interpretation
used by address equality. The exporter checks the installed accessor
by live declaration identity, the operation profiles and ordered refs,
and the literals `-1` and `0`. On the Lean side the extensions accept
only the installed typed index operands and the ordered `add`/`mul`
form. The Boolean reifier proves that:

- `a + (-1)*b ≤ 0` can quote as `a ≤ b`;
- `a + (-1)*b ≥ 0` can quote as `b ≤ a`.

Both equivalences use integer order in one shared interpretation. The
rules do not equate AST references, commute the captured operands, or
assume the truth of an address comparison. The raw normalized comparison
is still available with its original ordered children.

The first ordered comparison uses `[1478,1488]`; its inverse uses the
**same** ordered difference ref 8049 but `ge` (8058) instead of `le`
(8050). The other bounds use `[1488,1480]` and `[1478,1490]`. The
Boolean `same_loc!154` application is ref 1271 on ordered Events
`[670,667]`; the rewrite preserves it exactly.

| Row / ref | Native rule and ordered parents | Computed support |
| --- | --- | --- |
| 86 / 1543 | asserted original location equation | `[slot 448]` |
| 83 / 8070 | definition axiom | `[]` |
| 88 / 8075 | Boolean rewrite | `[]` |
| 87 / 8078 | typed comparison rewrite | `[]` |
| 85 / 8074 | MP `[86,87]` | `[slot 448]` |
| 84 / 8068 | MP `[85,88]` | `[slot 448]` |
| 82 / 8079 | unit resolution `[83,84]` | `[slot 448]` |

All local contexts are empty. The same packet checks the independent
Boolean axioms 90/ref 8076 and 92/ref 8077 without assumptions. It
preserves the other asserted frontier: 102/ref 1336 at slot 406,
114/ref 1339 at slot 407, and 126/ref 1354 at slot 412. These are
not dependencies of 82. `Pnvi82.sound` derives the ordered implication
clause `or [1271,8067]`, not `same_loc` on its own. It does not show
transfer of the native truth of slot 448.

## Remaining 89 branch

`89 ← [90,91]`, `91 ← [92,93,116]`, `93 ← [94,95,108]`.
90 and 92 are checked. The first unrepresented comparison leaf in
that ordered descent is 94, whose two premise bounds use the index of
`get_addr ?_483!71`. Its pointer is installed (294), but neither
application follows from being present as a pointer: the `get_addr`
application and its index need checked typed extensions. The live
exporter's address accessor is anchored in slot 407. A separate
arithmetic derivation is still needed for 94, and the equality-based
96/109/119/121 leaves and datatype/accessor/transitivity cone must be
checked in their exact order. In particular no equality to the
address of `_509_511!72` can be inferred from this export diagnostic.
89, 81, 69, 67, 54 and the independent 162/295 branch remain open.

## Reproduce

Apply `tools/cerberus-bmc/typed-or-pnvi-83-v1.patch` after the 131
overlay and enable `SILMARIL_BMC_TYPED_OR_PNVI_83=1` on the same
invocation (closed goal still 13). Run `python3 tools/cerberus-bmc/test-pnvi-82.py PACKET`
on the split bundle and attribution sidecar. The 300-row bundle SHA-256 is
`e3824a79baae000e4acf5b3d7c1b56251fcc5713af5642928d680c408a086d0e`.
The flag-off bundle, DAG, asserted leaves, native proof, installation and
sidecar are checked against the prior cut.
