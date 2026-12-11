# Public scalar resources at Tree Borrows publication

`Ownership.PublicScalar.Related` is the Iris-valued scalar relation over the
sparse runtime. Its pointer clause requires equal locations and numeric tags
with the persistent public fragment of the tag authority. Its call-ID clause
requires equal IDs and the persistent public-call token. Integers and function
names use equality. Source poison relates to any target scalar. Other constructor
pairs fail. The relation is persistent in every case.

The pointer fragment classifies the tag as public. With the composite world,
`observe_pointer` checks the exact kind-table entry and obtains the tag's
issued bounds on both sides. A pointer scalar can be related even when its
address has been freed or its permission disabled. Access availability still
belongs to the physical borrow rules. Equal function names alone supply no
installed body contract. Call-ID tokens may remain valid on the dead/issued
branch of the registry. Literal poison needs no taint witness. Frozen
`ispoison` instead uses taint evidence for the separate failed-read rule.

The existing guarded external-result slice shares the scalar case definition.
It still has no public-call name and keeps its previous restriction to source
poison for a target call ID. Evidence for pairs of concrete call IDs comes from
the public-call name in the admitted composite.

## Publication and physical observations

`PublicScalar.At` is the persistent one-byte public-location clause. Given an
actual target heap lookup, it provides a source heap lookup at the same address
and the related scalar resource. `read_at` also exposes the erased observation,
equality or source poison. This is a lookup rule for the byte already made
public. A physical copy through a tag still needs an access proof.

`Composite.publish_scalar` consumes the existing singleton active writer
fragments and strong call payload, checks the literal heap scalars against the
views, and changes the writer kind to persistent public ownership. It returns
the original composite at the same physical states with the empty payload and
no represented heaplets, along with `PublicScalar.At` and an arbitrary frame.
Publication itself is a ghost update. The underlying directional world still
has a pure scalar parameter. A local implication from the erased scalar
observation to that parameter is enough to reuse its publication rule. For the
canonical equality-or-poison parameter the implication is identity.

`Cleanup.EmptyMain.composite_publication` checks both installed `f` bodies
from empty main to the actual pointer result in the caller's let. They write
`0` and `10` respectively, and each returns the public root pointer after 13
selections. The source runs the existing alignment before publication. The
relation for the returned pointer survives publication as a frame and agrees
with the published world's tag table. Opening the public byte assertion at
the target byte `0` recovers the actual source lookup and scalar observation.

## Frozen anchors and remaining scope

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/logical_state.v:1253–1314,1321–1330` gives the five
  scalar constructors, pointwise result relation, persistence, and
  non-poison source inversions.
- `tree_borrows/logical_state.v:579–618,740–756` gives tag-kind
  ownership, public call tokens and taint. `tree_borrows/tkmap_view.v`
  gives public tag persistence and authority agreement.
- `tree_borrows/logical_state.v:145–175` uses the Iris scalar relation
  for each public location in the directional state interpretation.
- `tree_borrows/step_laws/steps_opt.v:33–119` publishes an active
  unique view with related values. `steps_read_write_simple.v:87–150`
  opens related places and uses source safety and borrow-state matching
  for actual copies.

The composite still uses the pure scalar projection for its general heap
clause. Replacing that clause with a persistent relation at every public
location requires resource transport across writes, allocation, and changes
of the private/public classification. General borrow and WF preservation,
arbitrary `EndCall`, guarded whole-table correspondence, full
`state_interp`, and adequacy remain open.
