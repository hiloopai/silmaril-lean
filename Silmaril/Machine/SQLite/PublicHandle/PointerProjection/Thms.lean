module

public import Silmaril.Machine.SQLite.PublicHandle.PointerProjection.Defs
import Silmaril.Proofs.Machine.SQLite.PublicHandle.PointerProjection.Laws

public section

namespace Silmaril.Machine.SQLite.PublicHandle.PointerProjection

open GlobalState
open GlobalState.ObjectGraph (Field Pointer Snapshot)

variable {HeapId Family Owner : Type} [BEq HeapId] [Hashable HeapId] [LawfulBEq HeapId]
variable {g : Snapshot HeapId Family Owner} {e : Exposure TaggedId} {nameOf : NameLookup HeapId}

/-- A public reference encodes a pointer resolving at the name's typed lifetime key. -/
theorem publishedPointer_iff {kind : Kind} {name : PublicId kind}
    {pointer : Pointer HeapId kind.objectKind} :
    publishedPointer g e name = some (Ref.ofPointer pointer) ↔
      ∃ id : LocalId kind.objectKind, e.lifetime name = some id.tagged ∧ g.Resolves pointer id :=
  Proofs.Machine.SQLite.PublicHandle.PointerProjection.publishedPointer_iff

/-- Reusing the numeric address of a retired allocation gives the old pointer no name. -/
theorem retired_allocation_no_name (reflects : Reflects nameOf g e) {kind : Kind}
    {pointer : Pointer HeapId kind.objectKind} {heap : HeapId}
    (provenance : pointer.allocation = .heap heap)
    (retired : g.resources.lookupAllocation heap = some (.freed ())) :
    nameOf kind (Ref.ofPointer pointer) = none :=
  Proofs.Machine.SQLite.PublicHandle.PointerProjection.retired_allocation_no_name reflects provenance retired

/-- Discharge the concrete field lookup from the internal payload agreement
and the two typed resolutions. -/
theorem follow_of_payload (rep : g.Represents) {kind : Kind} {id : LocalId kind.objectKind}
    (field : Field kind.objectKind .connection)
    {sourcePointer : Pointer HeapId kind.objectKind} {targetPointer : Pointer HeapId .connection}
    {target : LocalId .connection} {state : PresentState}
    {entry : Handle.Payload TaggedId Owner LocalFields kind.objectKind}
    (source : g.Resolves sourcePointer id) (resolved : g.Resolves targetPointer target)
    (inHistory : g.resources.objectHistory.lookup id.tagged = some (.present ⟨kind.objectKind, state, entry⟩))
    (key : target.tagged = connectionKey kind field entry) :
    g.follow id field = some (some targetPointer) :=
  Proofs.Machine.SQLite.PublicHandle.PointerProjection.follow_of_payload rep field source resolved inHistory key

/-- If the ID route succeeds, the local publication, residency and field
premises give the same public observations through the pointer route. -/
theorem project_commutes [DecidableEq HeapId] (rep : Corresponds g e nameOf)
    {roots : PublicHandle.Roots} {ids : Graph PublicId}
    (observed : projectIds e g.resources.objectHistory roots = .ok ids) :
    ∃ pointers, projectPointers g e roots = .ok pointers ∧ toIds nameOf pointers = .ok ids :=
  Proofs.Machine.SQLite.PublicHandle.PointerProjection.project_commutes rep observed

end Silmaril.Machine.SQLite.PublicHandle.PointerProjection
