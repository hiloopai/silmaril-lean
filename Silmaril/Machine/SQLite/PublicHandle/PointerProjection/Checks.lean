module

import Silmaril.Machine.SQLite.PublicHandle.PointerProjection.Thms
import Silmaril.Machine.SQLite.GlobalState.ObjectGraph.Thms
meta import Silmaril.Machine.SQLite.PublicHandle.PointerProjection.Defs

namespace Silmaril.Machine.SQLite.PublicHandle.PointerProjection.Checks

open GlobalState
open GlobalState.ObjectGraph (Pointer Snapshot)

private abbrev Fixture := Snapshot Nat Unit Unit
private abbrev FixtureHistory := Handle.HistoryOf TaggedId Unit LocalFields

private def db : LocalId .connection := ⟨0⟩
private def replacement : LocalId .connection := ⟨1⟩
private def stmt : LocalId .statement := ⟨0⟩
private def hidden : LocalId .statement := ⟨1⟩

private def dbPointer : Pointer Nat .connection := ⟨.heap 10, 0, ⟨1024⟩⟩
private def stmtPointer : Pointer Nat .statement := ⟨.heap 20, 0, ⟨2048⟩⟩
private def hiddenPointer : Pointer Nat .statement := ⟨.heap 20, 32, ⟨2080⟩⟩
private def replacementPointer : Pointer Nat .connection := ⟨.heap 11, 0, ⟨1024⟩⟩

private def scope : Allocator.Scope Unit Unit := ⟨(), (), 64, by decide⟩
private def block := scope.block 64 64 (by decide) (by decide)
private def ready : Handle.Connection Unit := ⟨(), .ready⟩
private def child : Handle.Dependent TaggedId Unit := ⟨db.tagged, ()⟩

private def graph : Fixture :=
  let history := (History.empty : FixtureHistory)
    |>.insert db.tagged (.present ⟨.connection, .live, ready⟩)
    |>.insert stmt.tagged (.present ⟨.statement, .live, child⟩)
    |>.insert hidden.tagged (.present ⟨.statement, .live, child⟩)
  let fields := IndexedStore.empty
    |>.insert db ⟨none, some hidden, []⟩
    |>.insert hidden ⟨db, .connectionHead, some stmt, none, []⟩
    |>.insert stmt ⟨db, .predecessorNext hidden, none, none, []⟩
  let locations := (∅ : Std.ExtHashMap TaggedId (ObjectGraph.Location Nat))
    |>.insert db.tagged ⟨.heap 10, 0, 32, 8⟩
    |>.insert stmt.tagged ⟨.heap 20, 0, 32, 8⟩
    |>.insert hidden.tagged ⟨.heap 20, 32, 32, 8⟩
  let resources : Allocator.State TaggedId Nat (Handle.Payload TaggedId Unit LocalFields) Unit Unit :=
    ⟨history, ∅⟩
  { resources := (resources.writeAllocation 10 (.live block)).writeAllocation 20 (.live block)
    fields, locations
    addressLimit := 4096
    heapBases := ((∅ : Std.ExtHashMap Nat ObjectGraph.Address).insert 10 ⟨1024⟩).insert 20 ⟨2048⟩
    staticStorage := ∅
    roots := ⟨[⟨.statement, rfl, some hidden⟩], []⟩ }

private def zombie : Fixture :=
  { graph with resources := { graph.resources with
      objectHistory := graph.resources.objectHistory.insert db.tagged (.present ⟨.connection, .zombie, ready⟩) } }

private def published : Option (Binding .db × Binding .stmt × Exposure TaggedId) := do
  let some (.opened .ok (some dbName), e) :=
    exposeReply Exposure.empty .open (.opened .ok (some db.tagged)) | none
  let some (.prepared .ok (some stmtName), e) :=
    exposeReply e (.prepare dbName .statement) (.prepared .ok (some stmt.tagged)) | none
  return (dbName, stmtName, e)

private def names (conn : PublicId .db) (statement : PublicId .stmt) : NameLookup Nat
  | .db, pointer => if pointer = Ref.ofPointer dbPointer then some conn else none
  | .stmt, pointer => if pointer = Ref.ofPointer stmtPointer then some statement else none
  | .blob, _ | .backup, _ => none

private def matchesIds (conn : PublicId .db) (statement : PublicId .stmt) (ids : Graph PublicId) : Bool :=
  match ids.nodes, ids.roots with
  | [⟨.db, dbId, .db .zombie false⟩, ⟨.stmt, stmtId, .stmt .cleanupOnly (some parent)⟩],
      [⟨.db, 0, .bound owned .owned⟩, ⟨.db, 1, .bound borrowed .borrowed⟩, ⟨.stmt, 2, .null⟩] =>
    decide (dbId = conn ∧ stmtId = statement ∧ parent = conn ∧ owned = conn ∧ borrowed = conn)
  | _, _ => false

-- An internal root and a connection field both reach the private Vdbe.
-- The public views agree and retain only the published connection and statement.
private def visible : Option Bool := do
  let (conn, statement, e) ← published
  let some (some borrowed) := dbAlias () graph.resources.objectHistory e (some statement) | none
  let roots : PublicHandle.Roots :=
    [⟨.db, 0, some conn⟩, ⟨.db, 1, some borrowed⟩, ⟨.stmt, 2, none⟩]
  let .ok pointers := projectPointers zombie e roots | none
  let [⟨.db, connRef, .db .zombie false⟩, ⟨.stmt, stmtRef, .stmt .cleanupOnly (some parent)⟩] :=
    pointers.nodes | none
  let [⟨.db, 0, .bound owned .owned⟩, ⟨.db, 1, .bound alias .borrowed⟩, ⟨.stmt, 2, .null⟩] :=
    pointers.roots | none
  let .ok ids := projectIds e zombie.resources.objectHistory roots | none
  let .ok relabeled := toIds (names conn.id statement.id) pointers | none
  let some ⟨.statement, some privateRoot⟩ := zombie.handleRoot 0 | none
  return decide (connRef = Ref.ofPointer dbPointer ∧ stmtRef = Ref.ofPointer stmtPointer ∧
      parent = connRef ∧ owned = connRef ∧ alias = connRef ∧ privateRoot = hiddenPointer ∧
      zombie.follow db .firstStatement = some (some hiddenPointer)) &&
    (names conn.id statement.id .stmt (Ref.ofPointer hiddenPointer)).isNone &&
    (activeKey e zombie.resources.objectHistory conn).isNone &&
    matchesIds conn.id statement.id ids && matchesIds conn.id statement.id relabeled

#guard visible == some true

-- A metadata link to a public DB cannot turn an unrelated concrete field into that edge.
private def rejectsBadField : Option Bool := do
  let (_, _, e) ← published
  let wrong : Fixture :=
    { graph with fields := graph.fields.insert stmt ⟨replacement, .connectionHead, none, none, []⟩ }
  let .ok _ := projectIds e wrong.resources.objectHistory [] | none
  let .error .inconsistentField := projectPointers wrong e [] | none
  return true

#guard rejectsBadField == some true

private def reused : Fixture :=
  let history := graph.resources.objectHistory
    |>.insert db.tagged (.freed .connection)
    |>.insert stmt.tagged (.freed .statement)
    |>.insert hidden.tagged (.freed .statement)
    |>.insert replacement.tagged (.present ⟨.connection, .live, ready⟩)
  { graph with
    resources := { (graph.resources.writeAllocation 10 (.freed ())).writeAllocation 11 (.live block) with
      objectHistory := history }
    fields := (((graph.fields.erase db).erase stmt).erase hidden).insert replacement ⟨none, none, []⟩
    heapBases := graph.heapBases.insert 11 ⟨1024⟩
    locations := graph.locations.insert replacement.tagged ⟨.heap 11, 0, 32, 8⟩
    roots := ⟨[], []⟩ }

private def reuseCheck : Option Bool := do
  let (old, _, e) ← published
  let some (.opened .ok (some fresh), e) :=
    exposeReply e .open (.opened .ok (some replacement.tagged)) | none
  let roots : PublicHandle.Roots := [⟨.db, 0, some old⟩, ⟨.db, 1, some fresh⟩]
  let .ok pointers := projectPointers reused e roots | none
  let [⟨.db, freshRef, .db .ready false⟩] := pointers.nodes | none
  let [⟨.db, 0, .retired⟩, ⟨.db, 1, .bound rootRef .owned⟩] := pointers.roots | none
  return decide (dbPointer.address = replacementPointer.address ∧
      freshRef = Ref.ofPointer replacementPointer ∧ freshRef ≠ Ref.ofPointer dbPointer ∧
      rootRef = freshRef ∧ fresh.id ≠ old.id) &&
    (publishedPointer reused e old.id).isNone &&
    (activeKey e reused.resources.objectHistory old).isNone &&
    (activeKey e reused.resources.objectHistory fresh).isSome

#guard reuseCheck == some true

#print axioms Ref.ofPointer_inj
#print axioms publishedPointer_iff
#print axioms retired_allocation_no_name
#print axioms follow_of_payload
#print axioms project_commutes

end Silmaril.Machine.SQLite.PublicHandle.PointerProjection.Checks
