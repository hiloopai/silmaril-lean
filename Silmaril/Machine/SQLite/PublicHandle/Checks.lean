module

import all Silmaril.Machine.SQLite.PublicHandle.Defs
import Silmaril.Machine.SQLite.PublicHandle.Thms
import Silmaril.Machine.SQLite.GlobalState.Store.Thms

namespace Silmaril.Machine.SQLite.PublicHandle.Checks

open GlobalState

private abbrev Other : ObjectKind → Type := fun _ => Unit
private abbrev History := Handle.HistoryOf Nat Nat Other

private def actor : Nat := 10
private def initial : History := GlobalState.History.empty
private def ready : Handle.Connection Nat := ⟨actor, .ready⟩
private theorem dbFresh : initial.Fresh 1 := GlobalState.History.lookup_empty 1
private def opened : History := initial.allocate 1 .connection ready dbFresh

private theorem lookupOpened : Handle.ConnectionAt opened 1 .live ready :=
  GlobalState.History.lookup_allocate_self ..

private theorem stmtFresh : opened.Fresh 2 :=
  (GlobalState.History.lookup_allocate_of_ne initial (by decide) .connection ready dbFresh).trans
    (GlobalState.History.lookup_empty 2)

private def prepared : History := opened.allocate 2 .statement ⟨1, actor⟩ stmtFresh

private theorem preparedFresh {id : Nat} (notDb : id ≠ 1) (notStmt : id ≠ 2) :
    prepared.Fresh id :=
  (GlobalState.History.lookup_allocate_of_ne opened notStmt .statement ⟨1, actor⟩ stmtFresh).trans
    ((GlobalState.History.lookup_allocate_of_ne initial notDb .connection ready dbFresh).trans
      (GlobalState.History.lookup_empty id))

private theorem hiddenFresh : prepared.Fresh 3 := preparedFresh (by decide) (by decide)

private def hidden : History := prepared.allocate 3 .statement ⟨1, actor⟩ hiddenFresh

private def withBlob : History :=
  hidden.allocate 4 .blob ⟨1, actor⟩
    ((GlobalState.History.lookup_allocate_of_ne prepared (by decide) .statement ⟨1, actor⟩
      hiddenFresh).trans (preparedFresh (by decide) (by decide)))

private theorem preparedDb : Handle.ConnectionAt prepared 1 .live ready :=
  (GlobalState.History.lookup_allocate_of_ne opened (by decide) .statement ⟨1, actor⟩ stmtFresh).trans
    lookupOpened

private def zombie : History := prepared.updatePresent 1 preparedDb .zombie ready

private theorem zombieStmt :
    zombie.lookup 2 = some (.present ⟨.statement, .live, ⟨1, actor⟩⟩) :=
  (GlobalState.History.lookup_updatePresent_of_ne prepared (by decide) preparedDb .zombie ready).trans
    (GlobalState.History.lookup_allocate_self ..)

private def withoutStmt : History := zombie.free 2 zombieStmt

private theorem withoutStmtDb : Handle.ConnectionAt withoutStmt 1 .zombie ready :=
  (GlobalState.History.lookup_free_of_ne zombie (by decide) zombieStmt).trans
    (GlobalState.History.lookup_updatePresent_self ..)

private def retired : History := withoutStmt.free 1 withoutStmtDb

private def reopened : History :=
  retired.allocate 5 .connection ready (by
    exact (GlobalState.History.lookup_free_of_ne withoutStmt (by decide) withoutStmtDb).trans
      ((GlobalState.History.lookup_free_of_ne zombie (by decide) zombieStmt).trans
        ((GlobalState.History.lookup_updatePresent_of_ne prepared (by decide) preparedDb .zombie ready).trans
          (preparedFresh (by decide) (by decide)))))

private def publicOpen : Option (Binding .db × Exposure Nat) := do
  let some (.opened .ok (some db), ledger) := exposeReply Exposure.empty .open (.opened .ok (some 1))
    | none
  return (db, ledger)

private def publicPrepare : Option (Binding .db × Binding .stmt × Exposure Nat) := do
  let (db, ledger) ← publicOpen
  let some (.prepared .ok (some stmt), next) :=
    exposeReply ledger (.prepare db .statement) (.prepared .ok (some 2)) | none
  return (db, stmt, next)

private def privateVdbeExample : Option Bool := do
  let (db, stmt, ledger) ← publicPrepare
  let some (.blob blob, next) := exposeReply ledger (.openBlob db) (.created 4) | none
  let .ok graph := projectIds next withBlob [⟨.db, 0, some db⟩, ⟨.stmt, 1, some stmt⟩] | none
  match graph.nodes with
  | [⟨.db, dbName, .db .ready false⟩, ⟨.stmt, stmtName, .stmt .active (some stmtDb)⟩,
      ⟨.blob, blobName, .blob .active (some blobDb)⟩] =>
      return decide (dbName = db.id ∧ stmtName = stmt.id ∧ blobName = blob.id ∧
        stmtDb = db.id ∧ blobDb = db.id)
  | _ => return false

#guard privateVdbeExample == some true

private def aliasAndCleanup : Option Bool := do
  let (db, stmt, ledger) ← publicPrepare
  let some (some borrowed) := dbAlias actor prepared ledger (some stmt) | none
  let roots : Roots := [⟨.db, 0, some db⟩, ⟨.db, 1, some borrowed⟩, ⟨.stmt, 2, some stmt⟩,
    ⟨.stmt, 3, none⟩]
  let .ok closed := projectIds ledger zombie roots | none
  let [⟨.db, dbName, .db .zombie false⟩, ⟨.stmt, stmtName, .stmt .cleanupOnly (some parent)⟩] :=
    closed.nodes | none
  let .ok reaped := projectIds ledger retired roots | none
  let [⟨.db, 0, .retired⟩, ⟨.db, 1, .retired⟩, ⟨.stmt, 2, .retired⟩, ⟨.stmt, 3, .null⟩] :=
    reaped.roots | none
  let some (.opened .ok (some replacement), next) :=
    exposeReply ledger .open (.opened .ok (some 5)) | none
  return decide (dbName = db.id ∧ stmtName = stmt.id ∧ parent = db.id ∧ borrowed.id = db.id ∧
    borrowed.role = .borrowed ∧ replacement.id ≠ db.id ∧ reaped.nodes.isEmpty = true) &&
    (translate ledger prepared (.close .legacy (some borrowed))).isNone &&
    (activeKey ledger zombie db).isNone &&
    (activeKey ledger zombie stmt).isSome &&
    (activeKey next reopened db).isNone &&
    (activeKey next reopened replacement).isSome

#guard aliasAndCleanup == some true

example : (match exposeReply (Exposure.empty : Exposure Nat) .open (.opened .error none) with
    | some (.opened .error none, exposure) => exposure.names.isEmpty
    | _ => false) = true := by decide +kernel

end Silmaril.Machine.SQLite.PublicHandle.Checks
