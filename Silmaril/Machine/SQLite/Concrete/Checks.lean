module

import Silmaril.Machine.SQLite.Concrete.Thms
import Silmaril.Machine.SQLite.VirtualMachine.Writable.Thms
import Silmaril.Machine.SQLite.VirtualMachine.Writable.Compile.Defs
import Silmaril.Semantics.Relational.UB.Defs

/-! # Concrete observations and genuine comparison of admitted outcomes

Demonstrates read-only and write observations with checked cases on a fixed
two-table database, singleton-lift/flatten coherence with the flat store,
and a genuine comparison in the requested order (less UB for a wider
recognizer, and more admitted outcomes for a wider footprint) over explicit
domains with no changes outside them. -/

namespace Silmaril.Machine.SQLite.Concrete.Checks

open Silmaril.Machine.SQLite.VirtualMachine.Writable
open Silmaril.Machine.SQLite.VirtualMachine.Writable.Compile (Stmt Literal)
open Silmaril.Machine.SQLite.Concrete
open Silmaril.Formats.Sqlite
open Silmaril.Relational.UB

-- ============================================================
-- § 1. Concrete state
-- ============================================================

private def mainDb : DbId := ⟨0⟩
private def usersKey : TableKey := ⟨1⟩
private def auditKey : TableKey := ⟨2⟩
private def users : TableId := ⟨mainDb, usersKey⟩
private def audit : TableId := ⟨mainDb, auditKey⟩

private def usersTable : TableState :=
  ⟨[(1, [.text "alice"]), (2, [.text "bob"])], by decide⟩
private def auditTable : TableState := ⟨[], by decide⟩

/-- Layered model: one database with two tables. -/
private def testDb : DatabaseState :=
  fun k =>
    if k = usersKey then some usersTable
    else if k = auditKey then some auditTable
    else none

private def testCollection : DbCollectionState :=
  DbCollectionState.singleton mainDb testDb

/-- Direct flat store (matches the existing `Writable.Checks` pattern so that
`decide` on the VM runner does not need to traverse the layered indirection). -/
private def testStore : Store := fun table =>
  if table = users then some [(1, [.text "alice"]), (2, [.text "bob"])]
  else if table = audit then some []
  else none

-- ============================================================
-- § 2. Flatten / flat-store coherence
-- ============================================================

/-- The layered model agrees with the direct flat store at each occupied table. -/
example : flatten testCollection users = testStore users := by decide
example : flatten testCollection audit = testStore audit := by decide

/-- A missing table agrees too. -/
example : flatten testCollection ⟨⟨7⟩, ⟨9⟩⟩ = testStore ⟨⟨7⟩, ⟨9⟩⟩ := by decide

-- ============================================================
-- § 3. Read observations (read-only)
-- ============================================================

/-- Looking up `alice` at rowid 1 in the users table. -/
example : observeRead testStore users 1 = ⟨users, 1, some [.text "alice"]⟩ := by decide

/-- Missing rowid 99 returns `none`. -/
example : observeRead testStore users 99 = ⟨users, 99, none⟩ := by decide

/-- The empty audit table has no rows. -/
example : observeRead testStore audit 1 = ⟨audit, 1, none⟩ := by decide

/-- A direct table lookup agrees with the flattened read observation. -/
example :
    usersTable.lookup 1 =
      (observeRead (flatten testCollection) users 1).result := by decide

-- ============================================================
-- § 4. Singleton lift/flatten roundtrip
-- ============================================================

/-- Singleton: one table in one database, flattened. -/
example :
    flatten (singleTable mainDb usersKey usersTable) users =
      some usersTable.entries :=
  flatten_singleTable_eq mainDb usersKey usersTable

/-- Singleton frame: other databases are absent. -/
example :
    flatten (singleTable mainDb usersKey usersTable) ⟨⟨7⟩, usersKey⟩ = none :=
  flatten_singleTable_other_db (by decide) usersKey usersTable

/-- Singleton frame: other tables in the same database are absent. -/
example :
    flatten (singleTable mainDb usersKey usersTable) ⟨mainDb, auditKey⟩ = none :=
  flatten_singleTable_other_key (by decide) usersTable

-- ============================================================
-- § 5. Write observation (writable VDBE)
-- ============================================================

/-- Catalog: slot 0 → main, root 2 → usersKey, root 3 → auditKey. -/
private def cat : Catalog where
  slot slot := if slot = 0 then some mainDb else none
  root db root :=
    if db = mainDb ∧ root = 2 then some usersKey
    else if db = mainDb ∧ root = 3 then some auditKey
    else none

private def op (name : String) (p1 p2 p3 : Int := 0) (p4 : Vdbe.P4 := .none) :
    Vdbe.RawInstruction :=
  {opcode := .name name, p1 := p1, p2 := p2, p3 := p3, p4 := p4}

/-- INSERT INTO audit VALUES (42), ending with Halt 0 (commit). -/
private def insertAudit : RawProgram :=
  #[op "Transaction" 0 1, op "OpenWrite" 0 3 0, op "NewRowid" 0 1,
    op "Int64" 0 2 0 (.integer 42), op "MakeRecord" 2 1 3,
    op "Insert" 0 3 1, op "Halt"]

private def writePolicy : Footprint := Footprint.ofList
  [.db mainDb .read, .db mainDb .write, .table users .read, .table audit .write]

/-- After INSERT INTO audit: the committed audit table has the new row. -/
example :
    let outcome := run writePolicy cat insertAudit 10 (Config.initial testStore)
    observeWrite testStore outcome audit =
      ⟨audit, some [], some [(1, [.integer 42])]⟩ := by decide

/-- The write to audit does not affect users (framing). -/
example :
    let outcome := run writePolicy cat insertAudit 10 (Config.initial testStore)
    observeWrite testStore outcome users =
      ⟨users, testStore users, testStore users⟩ := by decide

/-- Read observation after write: the committed store has the new row. -/
example :
    let committed := (run writePolicy cat insertAudit 10 (Config.initial testStore)).config.committed
    observeRead committed audit 1 = ⟨audit, 1, some [.integer 42]⟩ := by decide

-- ============================================================
-- § 6. Genuine comparison A: more admitted outcomes (footprint)
-- ============================================================

/-- A read-only footprint that does not allow writing `audit`. -/
private def readOnlyPolicy : Footprint := Footprint.ofList
  [.db mainDb .read, .table users .read, .table audit .read]

/-- Extract committed table state from a successful (halted) run, or `none`
if the run faulted or exhausted.  Projecting through this function makes the
comparison meaningful: a denied fault yields no committed state rather than a
different singleton (two singletons of distinct ordinary observations need
not be ordered by inclusion). -/
private def committedOnSuccess (out : Outcome) (table : TableId) : Option Rows :=
  if out.result = .halted then out.config.committed table else none

/-- Under a read-only policy the INSERT faults (denied). -/
example :
    (run readOnlyPolicy cat insertAudit 10 (Config.initial testStore)).result =
      .fault (.denied (.db mainDb .write)) := by decide

/-- Under the write policy the INSERT commits. -/
example :
    (run writePolicy cat insertAudit 10 (Config.initial testStore)).result =
      .halted := by decide

/-- Read-only projection: no successful committed state (the INSERT faults). -/
example :
    committedOnSuccess (run readOnlyPolicy cat insertAudit 10 (Config.initial testStore)) audit =
      none := by decide

/-- Write projection: the INSERT commits the new row. -/
example :
    committedOnSuccess (run writePolicy cat insertAudit 10 (Config.initial testStore)) audit =
      some [(1, [.integer 42])] := by decide

/-- **More admitted outcomes (projected).**  On the domain
`{INSERT INTO audit VALUES (42)}` with the test store, projecting to
committed audit state from successful (halted) runs: the read-only policy
yields `none` (the INSERT is denied) while the write policy yields
`some [(1, [.integer 42])]`.  The projected outcomes satisfy `none < some _`:
the read-only policy admits no successful commits on this program, the write
policy admits one.  No changes outside this domain. -/
theorem moreAdmitted :
    committedOnSuccess (run readOnlyPolicy cat insertAudit 10 (Config.initial testStore)) audit = none ∧
    committedOnSuccess (run writePolicy cat insertAudit 10 (Config.initial testStore)) audit =
      some [(1, [.integer 42])] :=
  ⟨by decide, by decide⟩

-- ============================================================
-- § 7. Genuine comparison B: less UB (narrow recognizer + lattice)
-- ============================================================

/-- A narrow statement recognizer that accepts only scans. -/
private def scanOnly : Stmt → Option Stmt
  | .scan table width => some (.scan table width)
  | _ => none

/-- A wider recognizer that also accepts inserts. -/
private def scanInsert : Stmt → Option Stmt
  | .scan table width => some (.scan table width)
  | .insert table values => some (.insert table values)
  | _ => none

/-- `scanInsert` is wider: it recognizes everything `scanOnly` does. -/
theorem scanInsert_wider : ∀ s r, scanOnly s = some r → scanInsert s = some r := by
  intro s r h
  match s with
  | .scan _ _ => exact h
  | .insert _ _ => simp [scanOnly] at h
  | .deleteRowid _ _ => simp [scanOnly] at h
  | .copy _ _ _ => simp [scanOnly] at h

/-- `scanOnly` does not recognize INSERT. -/
example : scanOnly (.insert audit [.integer 42]) = none := by decide

/-- `scanInsert` recognizes INSERT. -/
example : scanInsert (.insert audit [.integer 42]) =
    some (.insert audit [.integer 42]) := by decide

/-- Assign catastrophic UB level to a statement under a recognizer: recognized
statements get a defined (non-`⊤`) result set, unrecognized ones get `⊤`
(catastrophic UB). -/
private def catastrophicOf {α : Type} (recognize : Stmt → Option Stmt)
    (eval : Stmt → α) (s : Stmt) : Catastrophic α :=
  match recognize s with
  | some s' => Catastrophic.defined {eval s'}
  | none => ⊤

/-- **Less UB (pointwise).**  For every statement, the wider recognizer
(`scanInsert`) assigns at most the catastrophic UB of the narrower
(`scanOnly`).  When `scanOnly` recognizes a statement, `scanInsert` does too
(by `scanInsert_wider`), giving the same defined result (`le_refl`).  When
`scanOnly` does not recognize a statement, it assigns `⊤`, and anything is
`≤ ⊤` by `le_top`.

Domain: all of `Stmt`.  No changes outside this domain. -/
theorem widerLessUB {α : Type} (eval : Stmt → α) (s : Stmt) :
    catastrophicOf scanInsert eval s ≤ catastrophicOf scanOnly eval s := by
  simp only [catastrophicOf]
  match h : scanOnly s with
  | none => exact le_top
  | some r => simp [scanInsert_wider s r h]

/-- Concrete witness: at the INSERT input, `scanInsert` is defined where
`scanOnly` gives `⊤`. -/
example : catastrophicOf scanInsert (fun _ => (42 : Nat)) (.insert audit [.integer 42]) =
    Catastrophic.defined {42} := rfl

example : catastrophicOf scanOnly (fun _ => (42 : Nat)) (.insert audit [.integer 42]) =
    (⊤ : Catastrophic Nat) := rfl

-- ============================================================
-- § 8. Axiom checks
-- ============================================================

/--
info: 'Silmaril.Machine.SQLite.Concrete.flatten_singleTable_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Silmaril.Machine.SQLite.Concrete.flatten_singleTable_eq

/--
info: 'Silmaril.Machine.SQLite.Concrete.flatten_set_ne_db' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Silmaril.Machine.SQLite.Concrete.flatten_set_ne_db

end Silmaril.Machine.SQLite.Concrete.Checks
