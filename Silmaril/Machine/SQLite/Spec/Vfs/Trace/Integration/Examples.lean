module

import Silmaril.Machine.SQLite.Spec.Vfs.Trace.All

/-! # End-to-end examples across the trace layers

One program on two VFS names is run against the optional-blob store. Its log is then
read through each layer: the program seam, closed and open replay, collected ends,
scoped immutability, per-name bundles, filters by a set of names, and the root-file
caveat of tree snapshots. Concrete facts
are closed by kernel reduction (`rfl`/`decide`). -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Integration.Examples

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
open Silmaril.Machine.SQLite.Spec.Vfs.Interleaving
open Silmaril.Machine.SqliteVfs

/-- `"main"` holds `[1, 2, 3]` at `"db"`; `"wal"` holds `[]` at `"log"`. -/
def s₀ : Store String :=
  (Store.empty.set "main" "db" (some [1, 2, 3])).set "wal" "log" (some [])

/-- Append one byte to the journal, then overwrite the database's first byte. -/
def prog : Free String (Except Error Unit) := do
  let _ ← writeOp "wal" "log" 0 [9]
  writeOp "main" "db" 0 [7]

def walEvent : Event String := ⟨.write "wal" "log" 0 [9], .ok ()⟩
def mainEvent : Event String := ⟨.write "main" "db" 0 [7], .ok ()⟩

def s₁ : Store String := (s₀.set "wal" "log" (some [9])).set "main" "db" (some [7, 2, 3])

/-- The logged run, computed. -/
theorem prog_foldTrace : (prog.foldTrace storeHandler).run s₀ =
    ((.ok (), [walEvent, mainEvent]), s₁) := rfl

/-! ## Program seam: the log is a closed optional-blob replay -/

example : prog.Runs [walEvent, mainEvent] (.ok ()) ∧
    Replay storeRel s₀ [walEvent, mainEvent] s₁ :=
  (prog.run_foldTrace_storeHandler_iff_replay s₀ _ _ _).mp prog_foldTrace

/-- The same log under any ambient relation: a log never refutes external writers. -/
example (env : Store String → Store String → Prop) :
    Run env storeRel s₀ [walEvent, mainEvent] s₁ :=
  Free.run_storeRel_of_foldTrace env prog_foldTrace

/-! ## start → end by witness, start → Set end by collecting -/

/-- The store after the journal write is the midpoint of `replay_append`. -/
example : ∃ m, Replay storeRel s₀ [walEvent] m ∧ Replay storeRel m [mainEvent] s₁ :=
  (replay_append storeRel s₀ [walEvent] [mainEvent] s₁).mp
    ((prog.run_foldTrace_storeHandler_iff_replay s₀ _ _ _).mp prog_foldTrace).2

/-- The end is collected from the start over the program's complete traces. -/
example : s₁ ∈ post (Replay storeRel) {t | prog.Runs t (.ok ())} s₀ :=
  (Trace.Models.Free.run_fold_storeHandler_iff_post prog s₀ _ _).mp
    (by rw [← Free.fst_foldTrace]; exact congrArg (fun x => (x.1.1, x.2)) prog_foldTrace)

/-! ## Scopes: the actor writes `"main"`, yet `"wal"`-free scopes stay immutable -/

/-- With no external writers on `"other"`, the run keeps every file of `"other"`
fixed: a frozen witness for this log, not a claim about all hidden runs. -/
example (env : Store String → Store String → Prop)
    (henv : NoExternalWriters (Scope.vfs "other") env) :
    Immutable (Scope.vfs "other") env storeRel s₀ [walEvent, mainEvent] s₁ :=
  immutable_of_noWriteAttempts henv
    (by simp [NoWriteAttempts, WritesTo, Scope.vfs, walEvent, mainEvent])
    (Free.run_storeRel_of_foldTrace env prog_foldTrace)

/-- The log does contain a write attempt on `"main"/"db"`. -/
example : ¬ NoWriteAttempts (Scope.path "main" "db") [walEvent, mainEvent] :=
  fun h => h mainEvent (by simp) (by simp [WritesTo, Scope.path, mainEvent])

/-! ## Per-name bundles and interleavings -/

/-- Swapping the two writes changes the global order but not the bundle. -/
example : bundle [mainEvent, walEvent] = bundle [walEvent, mainEvent] := by
  funext n
  by_cases h : "main" = n
  · subst h; simp [bundle, project, walEvent, mainEvent, Event.vfsName, Op.vfsName]
  · by_cases h₂ : "wal" = n <;>
      simp_all [bundle, project, walEvent, mainEvent, Event.vfsName, Op.vfsName]

/-- Merging two names is noninjective, so no bundle map commutes with it. -/
example : ¬ ∃ g : Bundle Bool → Bundle Unit,
    ∀ t, bundle (Trace.mapName (fun _ : Bool => ()) t) = g (bundle t) := fun h =>
  absurd ((exists_bundle_naturality_iff _).mp h (a₁ := true) (a₂ := false) rfl) (by decide)

/-! ## Filters by an arbitrary set of names -/

/-- A finite set of names gives a computable filter. -/
example : Trace.restrict (· ∈ ({"wal"} : Finset String)) [walEvent, mainEvent] = [walEvent] :=
  rfl

/-- For any decidable set, moving into the subtype and back is the filter. -/
example {N : Type} (S : Set N) [DecidablePred (· ∈ S)] (t : Trace N) :
    (t.toSubtype (· ∈ S)).mapName Subtype.val = t.restrict (· ∈ S) :=
  Trace.toSubtype_mapName_val _ t

/-! ## Tree snapshots: a file at the root is unreachable -/

/-- `decodePath` never yields the empty component path, so no path reaches a root file. -/
example (b : Bytes) (p : String) :
    Store.ofTrees (fun _ : Unit => Tree.file b) () p = none := by
  have h : decodePath p ≠ [] := by simp [decodePath, List.splitOn_ne_nil]
  simp only [Store.ofTrees]
  cases hp : decodePath p with
  | nil => exact absurd hp h
  | cons c cs => rfl

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Integration.Examples
