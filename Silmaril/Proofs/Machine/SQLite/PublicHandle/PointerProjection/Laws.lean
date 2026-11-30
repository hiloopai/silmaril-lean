module

public import Silmaril.Machine.SQLite.PublicHandle.PointerProjection.Defs
import Silmaril.Machine.SQLite.GlobalState.ObjectGraph.Thms

public section

namespace Silmaril.Proofs.Machine.SQLite.PublicHandle.PointerProjection

open Silmaril.Machine.SQLite
open GlobalState
open GlobalState.ObjectGraph (Field PayloadAgrees Pointer Snapshot)
open PublicHandle
open PublicHandle.PointerProjection

variable {HeapId Family Owner : Type} [BEq HeapId] [Hashable HeapId] [LawfulBEq HeapId]
variable {g : Snapshot HeapId Family Owner} {e : Exposure TaggedId} {nameOf : NameLookup HeapId}

@[local simp] private theorem except_pure {E A : Type} (a : A) :
    (pure a : Except E A) = .ok a := rfl
@[local simp] private theorem except_bind_ok {E A B : Type} (a : A) (f : A → Except E B) :
    (.ok a >>= f) = f a := rfl
@[local simp] private theorem except_bind_error {E A B : Type} (e : E) (f : A → Except E B) :
    (.error e >>= f) = .error e := rfl
@[local simp] private theorem except_map_ok {E A B : Type} (a : A) (f : A → B) :
    f <$> (.ok a : Except E A) = .ok (f a) := rfl
@[local simp] private theorem except_map_error {E A B : Type} (e : E) (f : A → B) :
    f <$> (.error e : Except E A) = .error e := rfl
@[local simp] private theorem except_throw {E A : Type} (e : E) :
    (throw e : Except E A) = .error e := rfl

private theorem localId_iff {kind : Kind} {key : TaggedId} {id : LocalId kind.objectKind} :
    localId kind key = some id ↔ id.tagged = key := by
  cases key
  cases id
  simp [localId, LocalId.tagged, eq_comm, and_comm]

theorem publishedPointer_iff {kind : Kind} {name : PublicId kind} {pointer : Pointer HeapId kind.objectKind} :
    publishedPointer g e name = some (Ref.ofPointer pointer) ↔
      ∃ id : LocalId kind.objectKind, e.lifetime name = some id.tagged ∧ g.Resolves pointer id := by
  cases issued : e.lifetime name with
  | none => simp [publishedPointer, issued]
  | some key =>
    simp [publishedPointer, issued, Option.bind_eq_some_iff, localId_iff, Snapshot.Resolves,
      Ref.ofPointer_inj, eq_comm (a := key)]

theorem retired_allocation_no_name (reflects : Reflects nameOf g e) {kind : Kind}
    {pointer : Pointer HeapId kind.objectKind} {heap : HeapId}
    (provenance : pointer.allocation = .heap heap)
    (retired : g.resources.lookupAllocation heap = some (.freed ())) :
    nameOf kind (Ref.ofPointer pointer) = none := by
  cases named : nameOf kind (Ref.ofPointer pointer) with
  | none => rfl
  | some name =>
    obtain ⟨_, _, resolves⟩ := publishedPointer_iff.mp ((reflects _ name).mp named)
    exact (Snapshot.not_resolves_retired_allocation provenance retired resolves).elim

private theorem read_connection {Owner : Type} {kind : Kind} (field : Field kind.objectKind .connection)
    {entry : Handle.Payload TaggedId Owner LocalFields kind.objectKind} {fields : LocalFields kind.objectKind}
    {target : LocalId .connection} (payload : PayloadAgrees kind.objectKind entry fields)
    (key : target.tagged = connectionKey kind field entry) :
    field.read fields = some (some target) := by
  have injective {a b : LocalId .connection} (same : a.tagged = b.tagged) : a = b := by
    cases a
    cases b
    simpa [LocalId.tagged] using congrArg TaggedId.slot same
  cases kind <;> cases field
  all_goals
    simp only [Field.read]
    apply congrArg (fun id => some (some id))
    apply injective
    simp only [connectionKey] at key
    first
    | exact payload.symm.trans key.symm
    | exact payload.1.symm.trans key.symm
    | exact payload.2.symm.trans key.symm

theorem follow_of_payload (rep : g.Represents) {kind : Kind} {id : LocalId kind.objectKind}
    (field : Field kind.objectKind .connection)
    {sourcePointer : Pointer HeapId kind.objectKind} {targetPointer : Pointer HeapId .connection}
    {target : LocalId .connection} {state : PresentState}
    {entry : Handle.Payload TaggedId Owner LocalFields kind.objectKind}
    (source : g.Resolves sourcePointer id) (resolved : g.Resolves targetPointer target)
    (inHistory : g.resources.objectHistory.lookup id.tagged = some (.present ⟨kind.objectKind, state, entry⟩))
    (key : target.tagged = connectionKey kind field entry) :
    g.follow id field = some (some targetPointer) := by
  cases found : g.node id with
  | none => simp [Snapshot.Resolves, Snapshot.pointerTo, found] at source
  | some node =>
    have payload := rep.payload id inHistory (Snapshot.node_iff.mp found).1
    have targetFound : g.pointerTo target = some targetPointer := resolved
    simp [Snapshot.follow, found, read_connection field payload key, Snapshot.reference, targetFound]

omit [LawfulBEq HeapId] in
private theorem readNode_present {kind : Kind} {key : TaggedId} {node : Node PublicId kind}
    (read : readNode g.resources.objectHistory (e.nameFor .db) kind key = .ok (some node)) :
    ∃ object, g.resources.objectHistory.lookup key = some (.present object) ∧
      object.kind = kind.objectKind := by
  cases found : g.resources.objectHistory.lookup key with
  | none => cases kind <;> simp [readNode, found] at read
  | some entry =>
    cases entry with
    | freed actual => cases kind <;> simp only [readNode, found] at read <;> split at read <;> simp at read
    | present object =>
      refine ⟨object, rfl, ?_⟩
      obtain ⟨actual, state, payload⟩ := object
      change actual = kind.objectKind
      by_cases same : actual = kind.objectKind
      · exact same
      · cases kind <;> cases actual <;> simp_all [Kind.objectKind, readNode]

private theorem pointers_at (rep : Corresponds g e nameOf) {kind : Kind}
    {name : PublicId kind} {key object}
    (issued : e.lifetime name = some key)
    (entry : g.resources.objectHistory.lookup key = some (.present object))
    (kindEq : object.kind = kind.objectKind) :
    ∃ (id : LocalId kind.objectKind) (pointer : Ref HeapId kind),
      id.tagged = key ∧ localId kind key = some id ∧ requirePointer g e name = .ok pointer ∧
        requireName nameOf pointer = .ok name := by
  obtain ⟨id, keyEq, resident⟩ := rep.resident name issued entry kindEq
  obtain ⟨pointer, resolves⟩ := Option.isSome_iff_exists.mp resident
  have published := publishedPointer_iff.mpr ⟨id, issued.trans (congrArg some keyEq.symm), resolves⟩
  have reflected := (rep.publication (Ref.ofPointer pointer) name).mpr published
  exact ⟨id, Ref.ofPointer pointer, keyEq, localId_iff.mpr keyEq,
    by simp [requirePointer, published], by simp [requireName, reflected]⟩

omit [BEq HeapId] [Hashable HeapId] [LawfulBEq HeapId] in
private theorem traverseNode_commutes {kind : Kind} (node : Node PublicId kind)
    (edge : Field kind.objectKind .connection → PublicId .db → Except PointerProjection.Error (Ref HeapId .db))
    (agrees : ∀ field target, connectionName node field = some target →
      ∃ pointer, edge field target = .ok pointer ∧ requireName nameOf pointer = .ok target) :
    ∃ output, traverseNode edge node = .ok output ∧
      traverseNode (fun _ => requireName nameOf) output = .ok node := by
  have mapped (field) (slot : Option (PublicId .db)) (same : connectionName node field = slot) :
      ∃ result, slot.mapM (edge field) = .ok result ∧
        result.mapM (requireName nameOf) = .ok slot := by
    cases slot with
    | none => exact ⟨none, rfl, rfl⟩
    | some target =>
      obtain ⟨pointer, read, rename⟩ := agrees field target same
      exact ⟨some pointer, by simp [Option.mapM, read], by simp [Option.mapM, rename]⟩
  clear agrees
  cases node with
  | db phase reserved => exact ⟨.db phase reserved, rfl, rfl⟩
  | stmt phase db =>
    obtain ⟨pointer, read, rename⟩ := mapped .statementConnection db rfl
    exact ⟨.stmt phase pointer, by simp [traverseNode, read], by simp [traverseNode, rename]⟩
  | blob phase db =>
    obtain ⟨pointer, read, rename⟩ := mapped .blobConnection db rfl
    exact ⟨.blob phase pointer, by simp [traverseNode, read], by simp [traverseNode, rename]⟩
  | backup phase source destination =>
    obtain ⟨src, readSrc, renameSrc⟩ := mapped .backupSourceConnection source rfl
    obtain ⟨dst, readDst, renameDst⟩ := mapped .backupDestinationConnection destination rfl
    exact ⟨.backup phase src dst, by simp [traverseNode, readSrc, readDst],
      by simp [traverseNode, renameSrc, renameDst]⟩

private abbrev readRow : ((kind : Kind) × PublicId kind) →
    Except PublicHandle.Error (Option (NodeRow PublicId)) :=
  fun ⟨kind, name⟩ => do
    let some key := e.lifetime name | throw .unknownName
    return (← readNode g.resources.objectHistory (e.nameFor .db) kind key).map fun node => ⟨kind, name, node⟩

private abbrev readRoot : ((kind : Kind) × Nat × Option (Binding kind)) →
    Except PublicHandle.Error (RootRow PublicId) :=
  fun ⟨kind, slot, binding⟩ => do
    return ⟨kind, slot, ← observeRoot e g.resources.objectHistory binding⟩

variable [DecidableEq HeapId]

private theorem row_commutes (rep : Corresponds g e nameOf)
    (entry : (kind : Kind) × PublicId kind) {result}
    (read : readRow (g := g) (e := e) entry = .ok result) :
    ∃ row, pointerRow g e entry = .ok row ∧ row.mapM (idRow nameOf) = .ok result := by
  obtain ⟨kind, name⟩ := entry
  cases issued : e.lifetime name with
  | none => simp [readRow, issued] at read
  | some key =>
    cases decoded : readNode g.resources.objectHistory (e.nameFor .db) kind key with
    | error error => simp [readRow, issued, decoded] at read
    | ok node =>
      cases node with
      | none =>
        have : result = none := by simpa [readRow, issued, decoded] using read.symm
        subst result
        exact ⟨none, by simp [pointerRow, issued, decoded, Except.mapError, Option.mapM], rfl⟩
      | some node =>
        have : result = some ⟨kind, name, node⟩ := by
          simpa [readRow, issued, decoded] using read.symm
        subst result
        obtain ⟨object, entry, kindEq⟩ := readNode_present decoded
        obtain ⟨id, pointer, keyEq, typed, found, renamed⟩ := pointers_at rep issued entry kindEq
        obtain ⟨output, traversed, erased⟩ := traverseNode_commutes node (concreteEdge g e id)
          (nameOf := nameOf) (by
            intro field target selected
            obtain ⟨p, published, followed⟩ :=
              rep.field name id (by simpa only [keyEq] using issued)
                (by simpa only [keyEq] using decoded) field selected
            exact ⟨Ref.ofPointer p, by simp [concreteEdge, requirePointer, published, followed],
              by simp [requireName, (rep.publication (Ref.ofPointer p) target).mpr published]⟩)
        exact ⟨some ⟨kind, pointer, output⟩,
          by simp [pointerRow, issued, decoded, Except.mapError, Option.mapM, typed, found, traversed],
          by simp [idRow, Option.mapM, renamed, erased]⟩

omit [DecidableEq HeapId] in
private theorem root_commutes (rep : Corresponds g e nameOf)
    (entry : (kind : Kind) × Nat × Option (Binding kind)) {result}
    (read : readRoot (g := g) (e := e) entry = .ok result) :
    ∃ row, pointerRoot g e entry = .ok row ∧ idRoot nameOf row = .ok result := by
  obtain ⟨kind, slot, binding⟩ := entry
  cases binding with
  | none =>
    have : result = ⟨kind, slot, .null⟩ := by simpa [readRoot, observeRoot] using read.symm
    subst result
    exact ⟨⟨kind, slot, .null⟩, rfl, rfl⟩
  | some binding =>
    cases issued : e.lifetime binding.id with
    | none => simp [readRoot, observeRoot, issued] at read
    | some key =>
      cases found : g.resources.objectHistory.lookup key with
      | none => simp [readRoot, observeRoot, issued, found] at read
      | some object =>
        cases object with
        | freed actual =>
          by_cases same : actual = kind.objectKind
          · have : result = ⟨kind, slot, .retired⟩ := by
              simpa [readRoot, observeRoot, issued, found, same] using read.symm
            subst result
            exact ⟨⟨kind, slot, .retired⟩,
              by simp [pointerRoot, observeRoot, issued, found, same, Except.mapError, traverseRoot], rfl⟩
          · simp [readRoot, observeRoot, issued, found, same] at read
        | present object =>
          by_cases same : object.kind = kind.objectKind
          · have : result = ⟨kind, slot, .bound binding.id binding.role⟩ := by
              simpa [readRoot, observeRoot, issued, found, same] using read.symm
            subst result
            obtain ⟨_, pointer, _, _, resident, renamed⟩ := pointers_at rep issued found same
            exact ⟨⟨kind, slot, .bound pointer binding.role⟩,
              by simp [pointerRoot, observeRoot, issued, found, same, Except.mapError, traverseRoot, resident],
              by simp [idRoot, traverseRoot, renamed]⟩
          · simp [readRoot, observeRoot, issued, found, same] at read

private theorem list_commutes {A B C : Type} {first : A → Except PointerProjection.Error B}
    {second : B → Except PointerProjection.Error C} {direct : A → Except PublicHandle.Error C}
    (agrees : ∀ a c, direct a = .ok c → ∃ b, first a = .ok b ∧ second b = .ok c)
    {entries : List A} {values : List C} (read : entries.mapM direct = .ok values) :
    ∃ rows, entries.mapM first = .ok rows ∧ rows.mapM second = .ok values := by
  induction entries generalizing values with
  | nil =>
    have : values = [] := by simpa using read.symm
    subst values
    exact ⟨[], rfl, rfl⟩
  | cons entry entries ih =>
    cases current : direct entry with
    | error error => simp [List.mapM_cons, current] at read
    | ok value =>
      cases rest : entries.mapM direct with
      | error error => simp [List.mapM_cons, current, rest] at read
      | ok values' =>
        have : values = value :: values' := by simpa [List.mapM_cons, current, rest] using read.symm
        subst values
        obtain ⟨row, step, renamed⟩ := agrees entry value current
        obtain ⟨rows, steps, renamedRows⟩ := ih rest
        exact ⟨row :: rows, by simp [List.mapM_cons, step, steps],
          by simp [List.mapM_cons, renamed, renamedRows]⟩

private theorem filterMap_commutes {A B : Type} {f : A → Except PointerProjection.Error B}
    {inputs : List (Option A)} {outputs : List (Option B)}
    (read : inputs.mapM (fun x => x.mapM f) = .ok outputs) :
    (inputs.filterMap id).mapM f = .ok (outputs.filterMap id) := by
  induction inputs generalizing outputs with
  | nil =>
    have : outputs = [] := by simpa using read.symm
    subst outputs
    rfl
  | cons input inputs ih =>
    simp only [List.mapM_cons] at read
    cases input with
    | none =>
      have head : (none : Option A).mapM f = .ok none := rfl
      cases rest : inputs.mapM (fun x => x.mapM f) with
      | error error => simp [head, rest] at read
      | ok outputs' =>
        have : outputs = none :: outputs' := by simpa [head, rest] using read.symm
        subst outputs
        simpa using (ih (outputs := outputs') rest)
    | some input =>
      cases step : f input with
      | error error =>
        have head : (some input).mapM f = .error error := by simp [Option.mapM, step]
        simp [head] at read
      | ok value =>
        have head : (some input).mapM f = .ok (some value) := by simp [Option.mapM, step]
        cases rest : inputs.mapM (fun x => x.mapM f) with
        | error error => simp [head, rest] at read
        | ok outputs' =>
          have : outputs = some value :: outputs' := by simpa [head, rest] using read.symm
          subst outputs
          simp [List.mapM_cons, step, ih rest]

theorem project_commutes (rep : Corresponds g e nameOf) {roots : PublicHandle.Roots} {ids : Graph PublicId}
    (observed : projectIds e g.resources.objectHistory roots = .ok ids) :
    ∃ pointers, projectPointers g e roots = .ok pointers ∧ toIds nameOf pointers = .ok ids := by
  have expanded : projectIds e g.resources.objectHistory roots = (do
    let rows ← e.names.mapM (readRow (g := g) (e := e))
    let slots ← roots.mapM (readRoot (g := g) (e := e))
    pure ⟨rows.filterMap id, slots⟩) := by
    unfold projectIds
    congr 1
    congr 1
    funext row
    rcases row with ⟨kind, name⟩
    cases issued : e.lifetime name with
    | none => simp [readRow, issued]
    | some key =>
      cases decoded : readNode g.resources.objectHistory (e.nameFor .db) kind key <;>
        simp [readRow, issued, decoded]
  rw [expanded] at observed
  cases rows : e.names.mapM (readRow (g := g) (e := e)) with
  | error error => simp [rows] at observed
  | ok idRows =>
    cases slots : roots.mapM (readRoot (g := g) (e := e)) with
    | error error => simp [rows, slots] at observed
    | ok idSlots =>
      have : ids = ⟨idRows.filterMap id, idSlots⟩ := by simpa [rows, slots] using observed.symm
      subst ids
      obtain ⟨pointerRows, projectedRows, renamedRows⟩ :=
        list_commutes (fun entry _ read => row_commutes rep entry read) rows
      obtain ⟨pointerSlots, projectedSlots, renamedSlots⟩ :=
        list_commutes (fun entry _ read => root_commutes rep entry read) slots
      exact ⟨⟨pointerRows.filterMap id, pointerSlots⟩,
        by simp [projectPointers, projectedRows, projectedSlots],
        by simp [toIds, filterMap_commutes renamedRows, renamedSlots]⟩

end Silmaril.Proofs.Machine.SQLite.PublicHandle.PointerProjection
