# Directional public range copy in the Tree Borrows Iris composite

`Composite.Copy.read_transfer` uses the existing
`ProtectedWrite.SparseTreeEqual calls .forwards source target`. Its ordered
path/protector metadata gives the target tag test and the same access path,
independently of the permission maps. `ReadEntries` specializes the
per-offset permission comparison to three cases: equal entries, differing
Reserved conflict bits under an inactive protector, and the existing
`OneSidedSim` direction for a local read. In this last case the source can
be Frozen while the target is Active, or the source can be conflicted
Reserved while the target is unconflicted Reserved under a live protector.
None of these cases uses equality of selected trees.

Given an actual successful source borrow read, the source's materialized
read-invariant entries, and explicit compatible target entries, the lemma
derives the target borrow read directly from `applyAccessPerm`. Both reads
return their own original block map. Equal effective permissions alone
would permit an entry to be materialized where the original map had no
explicit entry. The explicit-entry condition is needed for exact physical
frame equality.

`Composite.Copy.match_directional` takes related Iris pointer operands and
equal sizes, an actual target primitive copy, and independent source
reducibility at the literal copy redex. In a no-fork runtime represented
as a leaf step, that reducibility is obtained by applying
`Concurrent.PoolSafe` to finite reachability and the actual selected
running slot, then unpacking the primitive witness. The rule inverts both
physical copies. It uses the Iris public heap for the ordered
`Copy.Results` resources and a successful source lookup at each address.
Both states are unchanged by the certified reads. The same directional
state, linear authorities, program tables, public-call and taint
registries, and caller frame are returned at the actual successors.

`Copy.Example.copy_two_bytes` initializes the Iris authorities over a
concrete pair of already allocated states and executes the copy on both.
The selected child has explicit initialized Reserved true on the source
and Reserved false on the target at both offsets. The checked results are
`[7, 12]` and `[poison, 12]` respectively. An unrelated second
allocation retains its public observation. This is a local physical
consumer with independently checked source access. The fixture does not
claim an empty-main trace producing its input states.

## Frozen rules and the boundary of the Lean proof

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/logical_state.v:165–172` puts the **source** trees first in
  `trees_equal C Forwards` and supplies equality of the live call sets.
  `tree_borrows/step_laws/steps_read_write_simple.v:87–140` uses source pool
  safety at the copy redex to obtain the successful source heap read,
  source tag presence, and source borrow access. It transfers success
  **from source to target**, derives the target heap read using equal heap
  domains, and inverts arbitrary target successors.
- `tree_borrows/trees_equal/trees_equal_more_access.v:628–650` requires
  `wf_trees` on both sides. On the receiving side, parents of initialized
  children with live protectors must be non-disabled, and parents of
  initialized children must be initialized. The starting side supplies tag
  presence and successful access. Writes additionally require `Forwards`. Reads do not
  require a particular direction of the supplied tree relation. The copy
  proof uses the forward instance supplied by the state relation.
- `tree_borrows/trees_equal/trees_equal_preserved_by_access.v:729–758`
  requires successful accesses on both sides, both `wf_trees`, Active
  parents for Active children and the no-active-cousins law on both sides,
  and starting-side tag presence. It concludes the same directional relation
  between the updated forests. The representation's metadata and tag
  uniqueness are in `Sparse.State.Valid`. The closest Lean hypotheses
  for the four inter-item laws are `Source.StateWF.protectedParents`,
  `moreInit`, `moreActive`, and `noActiveCousins`.
- `tree_borrows/step_laws/steps_read_write_simple.v:143–213` restores call
  and tag control, taint, the public-call registry and WF, and excludes
  private ownership of the read footprint using the successful target
  access. The Lean rule retains `PublicRange` as an explicit premise.

The admitted local entry checks suffice without the general inter-item WF
laws, and any prior WF is preserved by the proved state equalities.
Permission-changing reads, including a foreign read that turns target
Active into Frozen, and reads that materialize missing entries are outside
this rule. A broader proof needs the witness-dependent cases of
`PermEqUpTo` (pseudo-conflict, pseudo-disabled, disabled ancestors and
frozen ancestors), their Sparse WF transport, and restoration of
directional trees and tag/call control after actual entry updates.
General writes and EndCall, full `state_interp`, guarded whole-table
correspondence, and adequacy remain open.
