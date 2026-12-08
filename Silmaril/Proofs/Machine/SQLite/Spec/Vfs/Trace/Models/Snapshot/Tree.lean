module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Snapshot.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Compose

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
open Silmaril.Machine.SqliteVfs (Bytes)

variable {N : Type}

theorem encodePath_decodePath (p : String) : encodePath (decodePath p) = p := by
  simp [encodePath, decodePath, List.map_map, Function.comp_def]

theorem decodePath_injective {p q : String} (h : decodePath p = decodePath q) : p = q := by
  rw [← encodePath_decodePath p, h, encodePath_decodePath]

theorem decodePath_encodePath {cs : List String} (hcs : ∀ c ∈ cs, '/' ∉ c.toList)
    (hne : cs ≠ []) : decodePath (encodePath cs) = cs := by
  simp only [decodePath, encodePath, String.toList_ofList]
  rw [List.splitOn_intercalate]
  · simp [List.map_map, Function.comp_def]
  · simpa using hcs
  · simpa using hne

theorem decodePath_ne_nil (p : String) : decodePath p ≠ [] := by
  simp [decodePath, List.splitOn_ne_nil]

theorem ofTrees_root_file (b : Bytes) (n : N) (p : String) :
    Store.ofTrees (fun _ : N => Tree.file b) n p = none := by
  simp only [Store.ofTrees]
  cases h : decodePath p with
  | nil => exact absurd h (decodePath_ne_nil p)
  | cons c cs => rfl

theorem Tree.lookup_modify (t : Tree) (cs cs' : List String) (g : Bytes → Bytes) :
    (t.modify cs g).lookup cs' = if cs' = cs then (t.lookup cs).map g else t.lookup cs' := by
  induction t generalizing cs cs' with
  | absent => cases cs <;> cases cs' <;> simp [Tree.modify, Tree.lookup]
  | file b => cases cs <;> cases cs' <;> simp [Tree.modify, Tree.lookup]
  | dir child ih =>
    cases cs with
    | nil => cases cs' <;> simp [Tree.modify, Tree.lookup]
    | cons c cs =>
      cases cs' with
      | nil => simp [Tree.modify, Tree.lookup]
      | cons c' cs' =>
        simp only [Tree.modify, Tree.lookup, List.cons.injEq]
        by_cases hc : c' = c
        · subst hc
          simp [ih]
        · simp [hc]

variable [DecidableEq N]

theorem ofTrees_write (fs : N → Tree) (n : N) (p : String) (b : Bytes) (g : Bytes → Bytes)
    (hb : (fs n).lookup (decodePath p) = some b) :
    Store.ofTrees (fun n' => if n' = n then (fs n).modify (decodePath p) g else fs n') =
      (Store.ofTrees fs).set n p (some (g b)) := by
  funext n' p'
  simp only [Store.ofTrees, Store.set]
  by_cases hn : n' = n
  · subst hn
    simp only [↓reduceIte, Tree.lookup_modify, true_and]
    by_cases hp : p' = p
    · subst hp
      simp [hb]
    · have : decodePath p' ≠ decodePath p := fun h => hp (decodePath_injective h)
      simp [this, hp]
  · simp [hn]

theorem storeStep_ofTrees (fs : N → Tree) (o : Op N) :
    storeStep (Store.ofTrees fs) o = ((treeStep fs o).1, Store.ofTrees (treeStep fs o).2) := by
  cases o with
  | read n p off c =>
    simp only [storeStep, treeStep, Store.ofTrees]
    split <;> rename_i h <;> simp [h]
  | fileSize n p =>
    simp only [storeStep, treeStep, Store.ofTrees]
    split <;> rename_i h <;> simp [h]
  | write n p off d =>
    simp only [storeStep, treeStep]
    have : Store.ofTrees fs n p = (fs n).lookup (decodePath p) := rfl
    rw [this]
    split
    · rename_i h
      simp [h]
    · rename_i b hb
      simp only [hb]
      rw [ofTrees_write fs n p b _ hb]

theorem replay_ofTrees (fs : N → Tree) (tr : Trace N) (s' : Store N) :
    Replay storeRel (Store.ofTrees fs) tr s' ↔
      ∃ fs', Replay treeRel fs tr fs' ∧ s' = Store.ofTrees fs' :=
  replay_map Store.ofTrees (ofFun_map treeStep storeStep Store.ofTrees storeStep_ofTrees) fs tr s'

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models
