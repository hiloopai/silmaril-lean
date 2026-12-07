# Cerberus BMC: checked accessor reduction and congruence

This opt-in cut checks native nodes 687 and 689 of the pinned writable-global
`read_g` proof. Apply `tools/cerberus-bmc/typed-or-accessor-replay-v1.patch`
after the overlay chain in [Boolean replay](cerberus-bmc-boolean-replay.md).
Use the same pinned capture and v4 splitter, with
`SILMARIL_BMC_TYPED_OR_ACCESSOR_CUT=1`,
`SILMARIL_BMC_TYPED_OR_REPLAY_TABLE=1`, and
`SILMARIL_BMC_TYPED_OR_SCOPED_TARGET=687,689`. Run
`python3 tools/cerberus-bmc/test-accessor-replay.py PATH_TO_SPLIT_PACKET`.
The observer uses the same original solver invocation and proof. With the
flag unset the existing projection selection is unchanged.

- The scoped table adds a single application `(get-int 7581 619 534)`. Its
  head is borrowed from installed application 619, exact `Loaded_Int`
  constructor 0 field 0 (integer `get_Int`); argument 534 is the earlier
  specified constructor applied to integer ref 197 (17). The native observer
  checks live declaration identity and that both rows use the same live
  proof-only RHS. The kernel checker checks the packet-local role, sort,
  references and argument structure. No installed slot or tracker is added
  or replaced.
- Node 687/ref 7582 is premise-free reduction with exact constructor child
  197 on the left. The native datatype label is not a Lean premise.
- Node 689/ref 7583 lifts accepted parent 690/ref 623 (slot 169) through the
  same total accessor on both sides. The operand references match the ordered
  parent equality. The scoped checker retains both its local context and its
  asserted sources using the existing machinery. Only empty-context results
  are selectable. The computed supports are empty for 687 and `[169]` for 689.

`Replay.intDenote` now interprets this exact accessor via the shared
`loadedDenote`, not fallback assignment per application. `Installed.realize`
uses the same `Loaded.field` operation and the same fixed off-constructor
function as the existing typed SMT evaluator. This applies equally to the
installed getter and the proof-only application. It does not imply agreement
for arbitrary unrelated SMT operators. The observer remains the native
attribution boundary.

## Separate slot 1315 milestone

The slot-1315 prototype decomposes the *existing* `TypedOr.Packet.eval` in a
shared projection into the earlier queue rows, the separate effective tracker,
and the negated payload conjunction. It checks exact typed pointer and loaded
operand references and supports 22 of 32 Boolean leaves. The next unsupported
comparison is ref **7513**: `get_index_pnvi(get_addr(ptr)) ≥
__alloc_min(get_prov(ptr))`. It needs a total address-selector interpretation
(`get_addr` at 1338, `get_index_pnvi` at 1356) and the exact unary integer UF
(`__alloc_min` at 7512), shared across the comparisons. Do not replace those
applications with independent Boolean valuations. The decomposition is not
full model-of-query adequacy; slot 1315 is not yet fully reflected. Neither
this accessor cut nor the prototype checks the false root or proves UNSAT.
