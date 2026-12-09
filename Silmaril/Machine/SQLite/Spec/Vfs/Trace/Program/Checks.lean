module

import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Thms

/-! # Checked read and write programs

Tiny programs run against a one-file store. Each check is closed by kernel reduction
(`rfl` or `decide`), so the recorded traces, short reads and error replies below are
computed, not assumed. The axiom audit at the end pins the seam theorems to the
standard axioms. -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Checks

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs

/-- One VFS name, `"main"`, holding a three-byte file at `"db"`. -/
def s₀ : Store String := Store.empty.set "main" "db" (some [1, 2, 3])

/-! ## A short read is recorded as a short read -/

/-- Read four bytes from offset 1 of the three-byte file. -/
def shortReadProg : Free String ReadReply := readOp "main" "db" 1 4

def shortReadEvent : Event String := ⟨.read "main" "db" 1 4, .shortRead [2, 3, 0, 0]⟩

example : (shortReadProg.foldTrace storeHandler).run s₀ =
    ((.shortRead [2, 3, 0, 0], [shortReadEvent]), s₀) := rfl

example : shortReadProg.Runs [shortReadEvent] (.shortRead [2, 3, 0, 0]) :=
  (Free.runs_iff_complete? _ _ _).mpr (by decide)

example : Trace.Replays storeStep s₀ [shortReadEvent] s₀ :=
  ((Free.run_foldTrace_toStateM_iff storeStep shortReadProg s₀ _ _ _).mp rfl).2

/-- The replay interpreter rejects a trace whose event is a different operation. -/
example : shortReadProg.replay [⟨.read "main" "db" 0 4, .shortRead [2, 3, 0, 0]⟩] = none := by
  decide

/-! ## A write to a missing file is recorded with its error -/

def missingWriteProg : Free String (Except Error Unit) := writeOp "main" "missing" 0 [7]

def missingWriteEvent : Event String := ⟨.write "main" "missing" 0 [7], .error .invalidHandle⟩

example : (missingWriteProg.foldTrace storeHandler).run s₀ =
    ((.error .invalidHandle, [missingWriteEvent]), s₀) := rfl

/-- The store does not answer that write with success: a forged trace does not replay. -/
example (s : Store String) :
    ¬ Trace.Replays storeStep s₀ [⟨.write "main" "missing" 0 [7], .ok ()⟩] s := by
  intro h
  cases h with
  | cons hr _ =>
    change Except.error Error.invalidHandle = Except.ok () at hr
    nomatch hr

/-! ## Write then read: complete versus prefix -/

def writeEvent : Event String := ⟨.write "main" "db" 0 [9], .ok ()⟩
def readBackEvent : Event String := ⟨.read "main" "db" 0 1, .ok [9]⟩

/-- `writeRead` from `Spec.Vfs` logs both operations with their actual replies. -/
example : ((writeRead "main" "db" [9]).foldTrace storeHandler).run' s₀ =
    (.ok [9], [writeEvent, readBackEvent]) := rfl

example : (writeRead "main" "db" [9]).complete? [writeEvent, readBackEvent] = some (.ok [9]) := by
  decide

/-- After the write alone the program is still waiting: a prefix, not a complete trace. -/
example : (writeRead "main" "db" [9]).Prefix [writeEvent] ∧
    (writeRead "main" "db" [9]).complete? [writeEvent] = none :=
  ⟨(Free.prefix_iff_replay _ _).mpr (by decide), by decide⟩

/-- If the write fails, the program's own result differs from the recorded write error. -/
example : (writeRead "main" "missing" [9]).complete?
    [⟨.write "main" "missing" 0 [9], .error .invalidHandle⟩] = some (.error .ioWrite) := by
  decide

/-! ## Renaming -/

/-- Renaming `"main"` to `"aux"` renames the trace and keeps the short reply. -/
example : (shortReadProg.mapName fun _ => "aux").Runs
    [⟨.read "aux" "db" 1 4, .shortRead [2, 3, 0, 0]⟩] (.shortRead [2, 3, 0, 0]) :=
  Free.Runs.mapName (fun _ => "aux")
    ((Free.runs_iff_complete? shortReadProg [shortReadEvent] _).mpr (by decide))

/-! ## Axiom audit of the seam theorems -/

/--
info: 'Silmaril.Machine.SQLite.Spec.Vfs.Free.runs_iff_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Free.runs_iff_replay

/--
info: 'Silmaril.Machine.SQLite.Spec.Vfs.Free.run_foldTrace_toStateM_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Free.run_foldTrace_toStateM_iff

/--
info: 'Silmaril.Machine.SQLite.Spec.Vfs.Free.run'_fold_logHandler' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Free.run'_fold_logHandler

/--
info: 'Silmaril.Machine.SQLite.Spec.Vfs.Free.foldTrace_mapName' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Free.foldTrace_mapName

/--
info: 'Silmaril.Machine.SQLite.Spec.Vfs.Free.returning_bind' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Free.returning_bind

/--
info: 'Silmaril.Machine.SQLite.Spec.Vfs.Free.run_foldTrace_storeHandler_mapName' depends on axioms: [propext,
 Classical.choice]
-/
#guard_msgs in
#print axioms Free.run_foldTrace_storeHandler_mapName

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Checks
