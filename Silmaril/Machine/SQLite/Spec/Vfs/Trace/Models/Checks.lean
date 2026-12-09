module

import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Thms
import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Anchored.Thms
import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Collect.Thms
import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Scope.Thms
import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Snapshot.Thms
import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.ScopedView.Thms
import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Thms

/-! # Distinguishing examples for the trace models

One VFS (`N = Unit`) holding `"a" ↦ [1]` and no `"b"`. The examples separate:
forbidding write attempts from effectwise immutability (failed and no-op writes),
throughout from start-end readings (change and restore), per-path from global
immutability (an external change elsewhere), and what a log can tell about
external writers (nothing that excludes them). -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Checks

open Relation
open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
open Silmaril.Machine.SqliteVfs (Bytes ReadReply Error)

/-- The start store: `"a"` holds `[1]`, nothing else exists. -/
def s₀ : Store Unit := fun _ p => if p = "a" then some [1] else none

def noEnv : Store Unit → Store Unit → Prop := fun _ _ => False

def ev (o : Op Unit) (r : o.Resp) : Event Unit := ⟨o, r⟩

/-- A write to a missing file: attempted, rejected, no effect. -/
def failedWrite : Event Unit := ev (.write () "b" 0 [7]) (.error .invalidHandle)

/-- A write of the bytes already there: attempted, accepted, no effect. -/
def noopWrite : Event Unit := ev (.write () "a" 0 [1]) (.ok ())

def setA (b : Bytes) : Event Unit := ev (.write () "a" 0 b) (.ok ())

def readA : Event Unit := ev (.read () "a" 0 1) (.ok [1])

theorem s₀_set_a : s₀.set () "a" (some [1]) = s₀ := by
  funext n p
  simp only [Store.set, s₀]
  split <;> simp_all

theorem set_set (s : Store Unit) (p : String) (x y : Option Bytes) :
    (s.set () p x).set () p y = s.set () p y := by
  funext n q
  simp only [Store.set]
  split <;> simp_all

/-! ## Typed replies are checked -/

example : storeRel s₀ readA s₀ := rfl
example : ¬ storeRel s₀ (ev (.read () "a" 0 1) (.ok [2])) s₀ := by
  intro h
  cases congrArg Prod.fst h
example : ¬ storeRel s₀ (ev (.read () "b" 0 1) (.ok [1])) s₀ := by
  intro h
  cases congrArg Prod.fst h

/-! ## Write attempts versus effectwise immutability -/

theorem noop_step : storeStep s₀ (.write () "a" 0 [1]) = (.ok (), s₀) := by
  have : storeStep s₀ (.write () "a" 0 [1]) = (.ok (), s₀.set () "a" (some [1])) := rfl
  rw [this, s₀_set_a]

theorem failedWrite_frozen : Immutable Scope.global noEnv storeRel s₀ [failedWrite] s₀ :=
  ⟨rfl, s₀, .refl, s₀, ⟨s₀, ⟨rfl, rfl⟩, .refl⟩, rfl⟩

theorem noopWrite_frozen : Immutable Scope.global noEnv storeRel s₀ [noopWrite] s₀ :=
  ⟨rfl, s₀, .refl, s₀, ⟨s₀, ⟨noop_step, rfl⟩, .refl⟩, rfl⟩

example : ¬ NoWriteAttempts Scope.global [failedWrite] :=
  fun h => h failedWrite (List.mem_singleton_self _) trivial

example : ¬ NoWriteAttempts (Scope.path () "a") [noopWrite] :=
  fun h => h noopWrite (List.mem_singleton_self _) ⟨rfl, rfl⟩

/-! ## Change and restore: equal endpoints, not frozen -/

def s₂ : Store Unit := s₀.set () "a" (some [2])

theorem restore_run : Replay storeRel s₀ [setA [2], setA [1]] s₀ := by
  refine ⟨s₂, rfl, s₀, ?_, rfl⟩
  show storeStep s₂ (.write () "a" 0 [1]) = (.ok (), s₀)
  have : storeStep s₂ (.write () "a" 0 [1]) = (.ok (), s₂.set () "a" (some [1])) := rfl
  rw [this, s₂, set_set, s₀_set_a]

theorem step₁ : Replay storeRel s₀ [setA [2]] s₂ := ⟨s₂, rfl, rfl⟩

theorem restore_startEnd :
    AtStartEnd (fun x => Store.AgreeOn (Scope.path () "a") s₀ x) noEnv storeRel s₀
      [setA [2], setA [1]] s₀ :=
  ⟨fun _ _ _ => rfl, replay_le_run noEnv storeRel restore_run, fun _ _ _ => rfl⟩

theorem restore_not_immutable :
    ¬ Immutable (Scope.path () "a") noEnv storeRel s₀ [setA [2], setA [1]] s₀ := by
  intro h
  obtain ⟨m, hu, -⟩ := (frozen_append _ noEnv storeRel s₀ [setA [2]] [setA [1]] s₀).1 h
  have hm : m = s₂ := replay_storeRel_unique ((run_bot _ _ _ _).1
    (run_mono (fun _ _ h => h) (fun _ _ _ h => h) (throughout_run hu))) step₁
  have := immutable_end (S := Scope.path () "a") (env := noEnv) (step := storeRel) hu
  have := this () "a" ⟨rfl, rfl⟩
  subst hm
  simp [s₂, s₀, Store.set] at this

/-- `AtStartEnd` does not split at midpoints: the only midpoint violates it. -/
example : ¬ ∃ m,
    AtStartEnd (fun x => Store.AgreeOn (Scope.path () "a") s₀ x) noEnv storeRel s₀ [setA [2]] m ∧
    AtStartEnd (fun x => Store.AgreeOn (Scope.path () "a") s₀ x) noEnv storeRel m [setA [1]] s₀ := by
  rintro ⟨m, ⟨-, hr, hm⟩, -⟩
  have : m = s₂ := replay_storeRel_unique ((run_bot _ _ _ _).1 hr) step₁
  subst this
  simpa [s₂, s₀, Store.set] using hm () "a" ⟨rfl, rfl⟩

/-! ## External change elsewhere: per-path but not global immutability -/

def writerB : Store Unit → Store Unit → Prop := fun a b => b = a.set () "b" (some [9])

theorem writerB_quiet_a : NoExternalWriters (Scope.path () "a") writerB := by
  rintro a b rfl n p ⟨rfl, rfl⟩
  simp [Store.set]

theorem elsewhere_run : Run writerB storeRel s₀ [readA] (s₀.set () "b" (some [9])) :=
  run_gap_right writerB storeRel (replay_le_run writerB storeRel ⟨s₀, rfl, rfl⟩)
    (.single rfl)

example : Immutable (Scope.path () "a") writerB storeRel s₀ [readA] (s₀.set () "b" (some [9])) :=
  immutable_of_noWriteAttempts writerB_quiet_a
    (by intro e he; rw [List.mem_singleton] at he; subst he; exact id) elsewhere_run

example : ¬ Immutable Scope.global writerB storeRel s₀ [readA] (s₀.set () "b" (some [9])) := by
  intro h
  have := immutable_end h () "b" trivial
  simp [s₀, Store.set] at this

/-! ## A log does not decide whether external writers acted -/

/-- An ambient writer that may set `"a"` to `[2]` or back to `[1]`. -/
def flipA : Store Unit → Store Unit → Prop :=
  fun a b => b = a.set () "a" (some [2]) ∨ b = a.set () "a" (some [1])

theorem flipA_writes : ¬ NoExternalWriters (Scope.path () "a") flipA := by
  intro h
  have := h s₀ s₂ (.inl rfl) () "a" ⟨rfl, rfl⟩
  simp [s₂, s₀, Store.set] at this

/-- The same log, from the same start to the same end, is explained without any
ambient step and by a run whose gap passes through a changed file. -/
theorem log_underdetermines_writers :
    Replay storeRel s₀ [readA] s₀ ∧
      ∃ u, ¬ Store.AgreeOn (Scope.path () "a") s₀ u ∧ ReflTransGen flipA s₀ u ∧
        Run flipA storeRel u [readA] s₀ := by
  refine ⟨⟨s₀, rfl, rfl⟩, s₂, ?_, .single (.inl rfl), ?_⟩
  · intro h
    have := h () "a" ⟨rfl, rfl⟩
    simp [s₂, s₀, Store.set] at this
  · refine ⟨s₀, .single (.inr ?_), s₀, ⟨s₀, rfl, .refl⟩, rfl⟩
    rw [s₂, set_set, s₀_set_a]

/-! ## Collecting semantics -/

example : s₀ ∈ post (Replay storeRel) ({[readA]} ∪ {[failedWrite]}) s₀ :=
  ⟨[readA], .inl rfl, s₀, rfl, rfl⟩

example : post (Replay storeRel) {[ev (.read () "b" 0 1) (.ok [])]} s₀ = ∅ := by
  ext t
  simp only [post, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨m, hm, -⟩
  cases congrArg Prod.fst hm

/-! ## Seam with the core trace API -/

/-- Collected ends respect the associativity of `TraceSet.concat` from the core API. -/
example (T U V : TraceSet Unit) :
    post (Replay storeRel) ((T.concat U).concat V) s₀ =
      ⋃ m ∈ post (Replay storeRel) T s₀, ⋃ k ∈ post (Replay storeRel) U m,
        post (Replay storeRel) V k := by
  simp only [TraceSet.concat_assoc, post_seq (replay_compositional _)]

/-- Renaming the single VFS along `Unit → Bool` keeps the store replay. -/
example : ∃ t', Replay storeRel (fun b p => if b then none else s₀ () p : Store Bool)
      (Trace.mapName (fun _ => false) [readA]) t' :=
  (replay_storeRel_mapName (fun _ : Unit => false) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (show Replay storeRel s₀ [readA] s₀ from ⟨s₀, rfl, rfl⟩)).imp fun _ h => h.1

/-! ## Snapshots -/

/-- On an absent file the optional and total blob models disagree. -/
example : (storeStep s₀ (.read () "b" 0 2)).1 = .error .invalidHandle ∧
    (totalStep (fun _ _ => ([] : Bytes)) (.read () "b" 0 2)).1 = .shortRead [0, 0] := ⟨rfl, rfl⟩

example : decodePath "d/f" = ["d", "f"] := by
  simp [decodePath, List.splitOn_cons_eq_ite_modifyHead]
example : decodePath "" = [""] := by simp [decodePath]
example : decodePath "/x" = ["", "x"] := by
  simp [decodePath, List.splitOn_cons_eq_ite_modifyHead]

/-- A directory `d` with one file `f ↦ [1, 2, 3]`. -/
def tree₀ : Tree := .dir fun c => if c = "d" then .dir (fun c' => if c' = "f" then .file [1, 2, 3]
  else .absent) else .absent

example : Store.ofTrees (fun _ : Unit => tree₀) () "d/f" = some [1, 2, 3] := by
  simp [Store.ofTrees, decodePath, List.splitOn_cons_eq_ite_modifyHead, tree₀, Tree.lookup]
example : Store.ofTrees (fun _ : Unit => tree₀) () "d" = none := by
  simp [Store.ofTrees, decodePath, List.splitOn_cons_eq_ite_modifyHead, tree₀, Tree.lookup]
example : (storeStep (Store.ofTrees fun _ : Unit => tree₀) (.read () "d/f" 1 2)).1 = .ok [2, 3] := by
  rw [storeStep_ofTrees]
  simp [treeStep, decodePath, List.splitOn_cons_eq_ite_modifyHead, tree₀, Tree.lookup]
  rfl

/-! ## Scoped views of total blobs and trees -/

/-- Total blobs: `"a" ↦ [1]`, every other path empty. -/
def t₀ : TotalStore Unit := fun _ p => if p = "a" then [1] else []

def totalReadA : Event Unit := ev (.read () "a" 0 1) (totalStep t₀ (.read () "a" 0 1)).1

theorem total_global :
    ImmutableVia Store.ofTotal Scope.global (fun _ _ => False) totalRel t₀ [totalReadA] t₀ :=
  immutableVia_ofTotal_of_noWriteAttempts (fun _ _ h => h.elim)
    (by intro e he; rw [List.mem_singleton] at he; subst he; exact id)
    (replay_le_run _ _ ⟨t₀, rfl, rfl⟩)

/-- Scope laws: global gives per-VFS gives per-path. -/
example : ImmutableVia Store.ofTotal (Scope.vfs ()) (fun _ _ => False) totalRel t₀
    [totalReadA] t₀ :=
  immutableVia_anti (scope_vfs_le_global ()) total_global

example : ImmutableVia Store.ofTotal (Scope.path () "a") (fun _ _ => False) totalRel t₀
    [totalReadA] t₀ :=
  immutableVia_anti (scope_path_le_vfs () "a")
    (immutableVia_anti (scope_vfs_le_global ()) total_global)

/-- Two VFS names over trees: a write to name `true` keeps name `false` frozen. -/
def twoTrees : Bool → Tree := fun _ => tree₀

def writeTrue : Op Bool := .write true "d/f" 0 [9]

def writeTrueEv : Event Bool := ⟨writeTrue, (treeStep twoTrees writeTrue).1⟩

example : ImmutableVia Store.ofTrees (Scope.vfs false) (fun _ _ => False) treeRel twoTrees
    [writeTrueEv] (treeStep twoTrees writeTrue).2 :=
  immutableVia_ofTrees_of_noWriteAttempts (fun _ _ h => h.elim)
    (by intro e he; rw [List.mem_singleton] at he; subst he; exact Bool.noConfusion)
    (replay_le_run _ _ ⟨_, rfl, rfl⟩)

/-- Tree shape that no path observes: an empty directory `d` appears. -/
def root₁ : Tree := .dir fun _ => .absent

def root₂ : Tree := .dir fun c => if c = "d" then .dir (fun _ => .absent) else .absent

theorem root₁_lookup (cs : List String) : root₁.lookup cs = none := by
  cases cs <;> rfl

theorem root₂_lookup (cs : List String) : root₂.lookup cs = none := by
  rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩
  · rfl
  · simp only [root₂, Tree.lookup]; split <;> rfl
  · simp only [root₂, Tree.lookup]; split <;> rfl

/-- An ambient step that only adds the empty directory. -/
def growDir : (Unit → Tree) → (Unit → Tree) → Prop :=
  fun a b => a = (fun _ => root₁) ∧ b = (fun _ => root₂)

theorem growDir_quiet : NoExternalWritersVia Store.ofTrees Scope.global growDir := by
  rintro a b ⟨rfl, rfl⟩ n p _
  simp only [Store.ofTrees, root₁_lookup, root₂_lookup]

theorem growDir_run : Run growDir treeRel (fun _ => root₁) [] (fun _ => root₂) :=
  (run_nil _ _ _ _).2 (.single ⟨rfl, rfl⟩)

/-- Path contents are globally frozen … -/
example : ImmutableVia Store.ofTrees Scope.global growDir treeRel (fun _ => root₁) []
    (fun _ => root₂) :=
  immutableVia_ofTrees_of_noWriteAttempts growDir_quiet (fun _ h => (List.not_mem_nil h).elim)
    growDir_run

/-- … but the tree itself is not: `Frozen id` sees the new directory. -/
example : ¬ Frozen id growDir treeRel (fun _ => root₁) [] (fun _ => root₂) := by
  intro h
  have h' := congrFun (frozen_end (view := id) h) ()
  have := congrFun (Tree.dir.inj h') "d"
  simp at this

/-- A root file is not observable through the path codec. -/
example : Store.ofTrees (fun _ : Unit => Tree.file [1]) () "" = none := ofTrees_root_file _ _ _

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Checks
