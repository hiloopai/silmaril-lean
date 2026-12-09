# Tree Borrows control at offsets outside a public read

`Composite.Copy.match_freezing_range` replaces the original freezing
copy rule's off-allocation restriction with `ReadRangeFrame`. Represented
target view bytes and strong ensuring-access locations may share the
edited allocation, provided they are outside the physical read range.
The original `match_freezing` remains available and derives the new
premise from its off-allocation hypothesis. The public range,
independent source reducibility, stable source entries, and admitted
`UpdatingEntries` remain the physical and logical inputs.

`Copy.read_outside` inverts a successful Sparse borrow read. At an
unread address it exhibits the actual item map for that block and proves
that each mapped item retains its metadata and effective permission at
the address. The item itself can change at other offsets. The map
preserves the numeric-tag lookup and the permission projection used by
control predicates.

- `Copy.read_views_outside` transports the existing mixed interpretation's
  local-root, public, protected Reserved, and protected Active control.
  The local-root case retains a singleton tree. The public case traces
  each successor item back to its old item and transfers the liveness,
  own-permission, and other-item checks. The protected view cases use
  the preserved numeric-tag lookup, live protector, and projected
  permissions.
- `Copy.read_calls_outside` transports strong ensuring-access entries
  through the same lookup. The old live call and tag freshness still
  hold. The actual successor item has the same protector and same
  effective permission at the represented byte, so its liveness
  condition carries over.

The paired copy restores the original authority names and maps at the
physical successors. Its source state is unchanged. The target heap
and counters are unchanged, and the directional borrow relation is
restored by the existing permission-changing read proof.

## Checked example

`Copy.Example.copy_freezes_child` copies offsets zero and one through
the public root. The target child's two Active entries become Frozen.
The child also has a public view of integer 25 at offset two in that
same block. The proof allocates the target and source view authorities
and persistent fragments, uses the range matcher, and obtains the
target's post-read `PublicControl` from the restored interpretation.
It retains the target view fragment and the public observation at
`(2, 0)`. This example exercises represented tag control. The
strong-call result is a reusable theorem for all framed interpreted
entries and does not need an additional call in the example.

## Frozen anchors and scope

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/loc_controlled_laws.v:926–939` assumes a successful
  physical access, unchanged heap and call set, input WF, and presence
  of the accessing tag. It splits on the read interval of the selected
  block. The outside case, at lines 13–20, requires heap equality at the
  controlled location and uses lookup transport outside the interval.
  The Lean proof uses the direct Sparse list map for that outside case.
- `tree_borrows/tag_protected_laws.v:83–93` dispatches on weak and strong
  protector meaning under tree WF, a successful access, and live call
  membership. The ensuring-access proof at lines 14–51 distinguishes
  the touched case, where the access rejection condition matters, from
  the untouched case, where the permission is unchanged. Lean here
  transports the represented strong fragment at untouched offsets.
- `tree_borrows/tree_access_laws.v:177,274` gives the outside lookup in
  both directions. `tree_borrows/bor_semantics.v:104–112` fixes the
  range update on covered and uncovered entries.

The Lean rule retains the explicit outside-range premise for both
control forms. Control directly inside the read range and general
post-read `Source.StateWF` remain separate proofs. The transported
control assertions concern the represented tables and physical
lookups. General writes, EndCall, full `state_interp`, and adequacy
remain open.
