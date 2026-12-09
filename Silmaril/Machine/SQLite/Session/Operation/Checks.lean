module

public import Silmaril.Machine.SQLite.Session.Operation.Thms

@[expose] public section

namespace Silmaril.Machine.SQLite.Session.Operation.DatabaseOps.Checks

open Silmaril.Machine.SQLite.Session.Operation.DatabaseOps

inductive DemoOp where
  | tick
  | fail

inductive DemoErr where
  | stop
  deriving DecidableEq

instance : DatabaseOps Nat DemoOp Nat DemoErr where
  run db
    | .tick => (.ok db, db + 1)
    | .fail => (.error .stop, db + 10)

def unitView (_ : Nat) : Unit := ()

instance : LawfulPreserves (D := Nat) (Op := DemoOp) (Reply := Nat) (Err := DemoErr) unitView where
  run_preserves _ _ := rfl

theorem demo_batch_preserves_unit (db : Nat) (ops : List DemoOp) :
    unitView ((runBatch (D := Nat) (Op := DemoOp) (Reply := Nat) (Err := DemoErr) db ops).2) =
      unitView db :=
  runBatch_preserves (D := Nat) (Op := DemoOp) (Reply := Nat) (Err := DemoErr)
    (observe := unitView) db ops

/-- Batch errors stop before later operations, while retaining the failing
operation's poststate and earlier successful poststates. -/
theorem demo_batch_stops_on_error :
    runBatch (D := Nat) (Op := DemoOp) (Reply := Nat) (Err := DemoErr)
      0 [.tick, .fail, .tick] = (⟨[(0, 1)], some .stop⟩, 11) := by
  rfl

open Silmaril.Machine.SQLite.VirtualMachine.Writable (DbId TableKey TableId Store)

/-- A concrete landed logical-store read through the generic runner: missing
store entries return `none` and leave the store poststate unchanged. -/
def demoTable : TableId := ⟨⟨0⟩, ⟨0⟩⟩

def emptyStore : Store := fun _ => none

theorem logicalStore_missing_read :
    DatabaseOps.run
      (D := Store)
      (Op := LogicalStore.Read)
      (Reply := Option Silmaril.Machine.SQLite.VirtualMachine.Writable.Row)
      (Err := Empty) emptyStore ⟨demoTable, 7⟩ = (.ok none, emptyStore) := by
  rfl

theorem logicalStore_batch_keeps_poststate (reads : List LogicalStore.Read) :
    (runBatch
      (D := Store)
      (Op := LogicalStore.Read)
      (Reply := Option Silmaril.Machine.SQLite.VirtualMachine.Writable.Row)
      (Err := Empty) emptyStore reads).2 = emptyStore :=
  LogicalStore.runBatch_poststate emptyStore reads

def demoDiagnostic : Silmaril.Machine.SQLite.Spec.Shell.Diagnostic :=
  ⟨.admission, "demo rejection"⟩

def rejectingAdapter : ShellAdapter PUnit Empty DemoOp Nat DemoErr where
  admit _ := .error demoDiagnostic
  reply count := .changed count
  fault _ := demoDiagnostic

theorem rejectingAdapter_unchanged (db : Nat)
    (frame : Silmaril.Machine.SQLite.Spec.Shell.Frame PUnit Empty) :
    rejectingAdapter.runFrame (D := Nat) (Op := DemoOp) (Reply := Nat) (Err := DemoErr) db frame =
      (.error demoDiagnostic, db) :=
  ShellAdapter.runFrame_admissionError rejectingAdapter rfl

end Silmaril.Machine.SQLite.Session.Operation.DatabaseOps.Checks
