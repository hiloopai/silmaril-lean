# Public scalar allocation in the Tree Borrows Iris composite

`Composite.alloc_public` restores `WithPublicHeap` after an actual
target `alloc 1` head. It inverts that head to obtain the physical
fresh-block selector and the vacant borrow block. From the existing
directional relation it derives the same selection on the source heap
and the source borrow-block vacancy. The common freshness counter
fixes the returned numeric tag. The rule returns the physical source
allocation and re-establishes the interpretation at both successors.

The physical allocation inserts a singleton root with initialized
Active permission at byte zero and a lazy Disabled default. The
logical tag authority inserts a public kind at the old counter and
returns the persistent public tag fragment. Lack of a previous
authority entry follows from the interpretation's strict issued-tag
bounds. The new root has no represented heaplet. Existing heaplet
maps and the call authority remain owned at the same names.

The pure and resource-valued relations are restored together.

- The physical heap domains both gain the selected byte. The public
  heap footprint covers the selected block, where the checked
  allocator makes byte zero its only occupied address. The new byte
  receives a public scalar relation, and public lookups outside the
  block remain valid.
- Interpreted strong call entries have actual old tree witnesses and
  still use those blocks and paths. The projected call payload is
  unchanged. Old private heaplet witnesses outside the selected
  block retain their paths and known tag kinds.
- Local and protected heaplet control entails an old physical tree.
  Public views have the weaker conditional control law. At the
  selected fresh block an old represented public tag cannot name the
  newly issued root, even when such a view is present.
- The public-call registry uses the unchanged call set and call
  counter. The source taint map is transported through the actual
  allocation, using the issued-tag bound even for taint on a
  previously absent block. Program ownership and unrelated frames
  are retained.

The prior pure scalar parameter must accept the initial poison pair.
`Composite.alloc_public_initialized` adds the checked initializing
store on each new root, deriving both physical store heads. It uses
the Iris relation for the stored pair and its local projection into
the pure scalar parameter. These stores change only the scalar at the
new byte, so the source taint evidence depends on exactly the same
borrow fields as at the allocation successor.

## Checked installed client

`Cleanup.EmptyMain.publication_pointer_extension_world` consumes the
existing installed publication proof, executes the follow-on
allocation, let binding and root store under the same installed
tables, and restores the composite at the two physical pointer-store
endpoints. The new root is registered public. The earlier full
empty call fragment is framed. The restored heap supplies public
observations at the old integer writer byte and the new pointer byte.
The stored pointer uses the persistent public tag from the actual
installed return, independently of the new allocation's root token.

## Frozen anchors and supported scope

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/step_laws/steps_refl.v:24–172` gives the public
  allocation rule, including fresh tag insertion, physical heap and
  tree extension, public-call and taint preservation, and frames for
  old call and tag interpretations.
- `tree_borrows/inv_accessors.v:132–172` gives the frozen control
  transport through allocation. `tree_borrows/expr_semantics.v:417–441`
  defines the fresh-block and initialized memory operation.
- `tree_borrows/logical_state.v:140–175,605–635,740–754,805–828` gives
  the public/private state clause and the public-call, taint and
  borrow-world fields.

This rule covers the checked one-scalar allocation head and its
canonical root initialization. It uses the existing strong call and
mixed heaplet interpretations. General allocator ranges and general
state-WF transport are outside this slice. Given prior WF, the existing
`Entry.Allocation.state_with_cell_wf` theorem handles the sparse
one-cell operation independently. General `state_interp`, arbitrary
`EndCall`, guarded whole-table correspondence, and adequacy remain open.
