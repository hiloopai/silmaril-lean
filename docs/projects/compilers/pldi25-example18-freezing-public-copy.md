# A permission-changing directional public copy

`Composite.Copy.read_freezing_transfer` derives a physical target
borrow read from a successful source read under
`ProtectedWrite.SparseTreeEqual calls .forwards source target`.
At a covered entry the rule admits the stable cases from #7363 and the
forward pair of initialized Frozen on the source and initialized Active
on the target with no live protector. A foreign read leaves the source
Frozen and changes the target permission to Frozen. The new pair
uses `PermEqUpTo.refl`.

The source entries are materialized and stable. The target entries
are explicitly present and classified by `UpdatingEntries`. The
executable map of target items produces the replacement tree. At each
covered offset, the proof constructs the post-entry relation from the
physical `applyAccessPerm` result. At every other offset, the projected
trees at that offset are unchanged, so the original witnesses apply.
The target access replaces only the selected block. This proves the
directional post-relation without an assumed post-tree relation.

`Composite.Copy.match_freezing` independently requires source
reducibility at the literal copy redex and inverts the actual target
primitive successor. Iris-related pointer operands align the place.
The heap produces pointwise result resources and the `PublicRange`
premise excludes a private interpretation on the read range.
`ReadFrame` additionally excludes represented target view bytes and
ensuring-access locations on the edited allocation. For represented
locations on other allocations, the proof re-establishes tag control
and strong call control from exact physical block and heap lookups.
The source is unchanged, so its taint interpretation and projections
remain available. The same public-call registry, authority names,
installed tables, and arbitrary Iris frame are returned in the
composite at the physical successors.

`Copy.Example.copy_freezes_child` reads two bytes through the root
tag of a preallocated block. The child's two initialized Active
entries on the target become Frozen, while the initialized Frozen
source entries stay Frozen. The target returns `[7, 12]` and the
source returns `[poison, 12]`. The proof retains the separate
allocation's public observation. The fixture starts at allocated
states and checks the physical copy on each side.

## Frozen anchors and remaining witnesses

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/trees_equal/trees_equal_base.v:68–135` defines the
  directional Frozen/Active and Reserved cases and the general
  permission witnesses. The asymmetric case of
  `trees_equal_preserved_by_access.v:526–555` inspects the actual
  per-offset updates and derives reflexive or directional post-entries.
- `tree_borrows/trees_equal/trees_equal_preserved_by_access.v:672–688,729–758`
  requires tag uniqueness and parent activity and no-active-cousins
  laws on each side, related initial trees, source tag presence, and
  both successful accesses. `trees_equal_more_access.v:628–650` also
  uses receiving-side initialized-parent and protected-child
  non-disabled-parent laws to derive target access from source success.
  Their Sparse counterparts are in `Sparse.State.Valid.metadata` and
  `Source.StateWF`. This fragment checks exact entry shapes and
  common ordered metadata directly, so the general inter-item laws
  are unnecessary for its post-tree argument.
- `tree_borrows/step_laws/steps_read_write_simple.v:87–140,143–213`
  obtains source borrow access from selected source pool safety, then
  transfers target access and restores the world. Frozen tag-control
  and call-protector restoration at arbitrary locations use
  `loc_controlled_laws.v:926–939` and
  `tag_protected_laws.v:83–93`, respectively. The Lean rule uses the
  derived off-block frame for represented entries and retains an
  explicit public range.

Further permission updates require handling lazy entry materialization
and source changes, and transporting the witness-dependent cases
`pseudo`, `pseudoDisabled`, `disabledParent`, and `frozenParent`
at covered offsets. General represented tag and call control on the
changed allocation and general post-read `Source.StateWF` are separate
obligations. General writes, EndCall, full `state_interp`, and adequacy
remain open.
