# Public range copy in the Tree Borrows Iris composite

`Composite.Copy.match_pointer` takes an Iris relation between the two
pointer operands. It obtains location and numeric tag equality from that
resource, combines it with size equality, and uses
`Composite.Copy.match_primitive` to invert any actual primitive successor
of the positive-size literal copy. The runtime supplies `Source.HeadBounds`.
The target transition supplies tag presence and the actual heap scan. The source scan follows by
opening the Iris public-heap clause at each address in order. This produces
`Copy.Results`, including the source-poison case of `PublicScalar.Related`.

The borrow access is checked separately. Both states have the same selected
sparse tree, and the directional world gives live-call-set equality.
`Copy.Materialized` requires each item at each covered offset to have the
explicit permission entry that the executable read computes. With tag
presence, `Copy.read_blocks` derives a successful access in each heap and
proves that each full block map is unchanged. This supplies source
reducibility locally. The two physical states frame the installed tables,
call and tag views, public-call registry, source taint authority and any
caller-supplied Iris frame. Whole-state or unrelated-block equality is
unnecessary.

`Cleanup.EmptyMain.publication_pointer_copy` uses the composite from the
installed publication and pointer extension. It uses the fresh public tag
fragment to construct the input pointer relation, physically dereferences
the second allocation's fresh public root and copies the byte under the
actual pair of installed tables. The source step is obtained from the
generic matcher. The copy returns the earlier public
pointer with its tag fragment. The proof retains the full empty call
fragment and the public observation at the first allocation. The instance
has size one. The reusable rule scans any positive-size range in the
current Sparse copy semantics.

## Frozen anchors and remaining laws

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/step_laws/steps_read_write_simple.v:87–140` separates the
  zero-size rule, extracts source heap and borrow access from selected
  pool safety, establishes target progress using directional tree
  comparison and both states' WF, and inverts every target head successor.
- `tree_borrows/step_laws/steps_read_write_simple.v:143–213` restores
  taint, public calls, call and tag interpretation, and both states' WF.
  It obtains the public observations by excluding private ownership using
  the actual successful target access and tag control.
- `tree_borrows/logical_state.v:140–175,1253–1288` specifies the public and
  private heap alternatives and the persistent scalar and value relations.
  Literal source poison is allowed by the scalar relation. The failed-access
  poison case is commented out in the frozen copy proof.

The admitted rule uses an explicit public footprint at the current
heaplet and call projections. Removing it requires deriving
`protected_priv_loc_does_not_survive_access` for the represented ownership
and physical read. Supporting different selected trees or reads that
change borrow entries requires the read instances of
`trees_equal_more_access.v:628` and
`trees_equal_preserved_by_access.v:729`, plus restoration of tag control
and call witnesses for the changed entries. The present rule preserves any
prior WF by the derived physical equalities. General writes and EndCall,
full `state_interp`, guarded whole-table correspondence and adequacy remain
open.
