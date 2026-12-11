# Iris public heap for the admitted Tree Borrows composite

`PublicHeap.Related` owns the directional public-heap clause at the
actual sparse states. It asserts equality of the two physical heap
domains. Every present target byte has either a persistent
`PublicScalar.At` assertion or an actual private witness from the
target heaplet and call projections. The disjunction allows overlap
between the two alternatives. It does not impose a separate public
set or require public values for private bytes. A public observation
uses the source lookup at the same location and the Iris scalar
relation, including source poison and the public fragments required
by pointers and call IDs.

`PublicHeap.project` erases the heap resources into the existing
`StateRel` with equality-or-source-poison observations. The existing
directional proof provides the independent block, freshness, call and
ownership clauses. Erased equality supplies no public fragments. At
empty entry the domain condition is reflexive and there are no target
lookups, so the heap assertion requires no fragments.

## Publication and footprints

`PublicHeap.update` takes an explicit footprint covering both modified
bytes and locations that can lose private evidence. It requires equal
post-state domains; outside the footprint, it transports each public
observation along unchanged lookups on both sides and transports
private witnesses along the stated implication. At covered present
locations, the caller provides the new public resource or the new
private witness. `PublicHeap.publish` is the no-heap-change singleton
instance of this rule.

`Composite.WithPublicHeap` combines the clause with the admitted
composite at its actual source layout and authoritative tables.
`Composite.publish_heap` consumes the existing active writer and
strong call fragments and a resource-valued scalar relation. It uses the
checked publication rule to recover the newly public byte. The old
single represented writer could justify privacy only at that address,
so all other allocated bytes already have their public observations.
The rule places no singleton restriction on either physical heap.
The underlying pure world is retained for compatibility with physical
rules that still use it.

The installed publication client starts with the stronger empty
interpretation. Once the writers have run and the source alignment is
complete, its single allocated byte is proved private by the actual
active view and its ensuring-access entry. Publication establishes
the public heap, from which the client opens the byte observation. The
public root pointer is the actual return of the two installed bodies.

A separate follow-on command under the same installed tables allocates
block 2 and stores that returned pointer there. The checked physical
runs and the footprint rule give the Iris heap clause at this two-byte
endpoint. The writer byte remains public outside the allocation
footprint, and the new pointer byte uses the original persistent public
tag fragment. The heap-clause result remains available as a projection
of the [composite allocation restoration](pldi25-example18-public-allocation.md).

## Frozen anchors and remaining scope

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/logical_state.v:140–175` gives the directional public
  lookup, the local and ensuring-access private exceptions, equal
  domains, and persistence of the state relation.
- `tree_borrows/logical_state.v:1253–1288` gives the scalar/result cases,
  public fragments, and source-poison allowance.
- `tree_borrows/step_laws/steps_opt.v:33–119` uses the logical values to
  publish the selected active view. `steps_refl.v:24–95` handles the
  independent heap extension at a fresh allocation.
- `tree_borrows/logical_state.v:805–828,1507–1546` places the heap clause
  within borrow interpretation and initializes the empty authorities.

The named slice uses the existing sparse projections for private
heaplets. Extending it through general borrow/WF transitions requires
physical and authority restoration at each successor, along with the
public footprint proof. General `EndCall`, guarded whole-table
correspondence, full `state_interp`, and adequacy remain open.
