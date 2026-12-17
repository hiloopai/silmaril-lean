module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations

public theorem exportNames (gs : List Slot) (k : Nat) :
    (exportList gs k).map Wasm.Export.name = names gs := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    simp only [exportList, List.zipIdx_cons, List.flatMap_cons, List.map_append]
    rw [show ((gs.zipIdx (k+1)).flatMap atIndex).map Wasm.Export.name = _ from ih _]
    simp [names, atIndex, Function.comp_def]

private def target (i : Nat) : Wasm.ExternIdx := .global ⟨Convert.idx i⟩

private theorem atIndex_filter (x : Slot × Nat) (t : Wasm.ExternIdx) :
    (atIndex x).filter (fun e => e.index == t) =
      if target x.2 = t then atIndex x else [] := by
  rcases x with ⟨⟨g, _ | n⟩, i⟩ <;> simp [atIndex, Slot.names, target, List.filter_cons, beq_iff_eq]

private theorem miss (xs : List (Slot × Nat)) (t : Wasm.ExternIdx)
    (h : ∀ x ∈ xs, target x.2 ≠ t) :
    (xs.flatMap atIndex).filter (fun e => e.index == t) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, atIndex_filter, ite_eq_right (h _ (by simp)),
      ih (fun y hy => h _ (by simp [hy])), List.nil_append]

public theorem exportLookup (gs : List Slot) (k : Nat) (hcap : k + gs.length ≤ 2^32)
    (x : Slot × Nat) (hx : x ∈ gs.zipIdx k) :
    (exportList gs k).filter (fun e => e.index == .global ⟨Convert.idx x.2⟩) = atIndex x := by
  change (exportList gs k).filter (fun e => e.index == target x.2) = _
  have inj {i j : Nat} (hi : i < 2^32) (hj : j < 2^32) (he : target i = target j) : i = j := by
    have eq : Convert.idx i = Convert.idx j := by simpa [target] using he
    simpa only [Convert.idx, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg Fin.val eq
  induction gs generalizing k with
  | nil => simp at hx
  | cons g gs ih =>
    simp only [List.length_cons] at hcap
    have ne (y : Slot × Nat) (hy : y ∈ gs.zipIdx (k+1)) : target y.2 ≠ target k := by
      have lo := List.le_snd_of_mem_zipIdx hy
      have hi := List.snd_lt_of_mem_zipIdx hy
      intro eq
      have := inj (by omega) (by omega) eq
      omega
    simp only [exportList, List.zipIdx_cons, List.flatMap_cons, List.filter_append, atIndex_filter]
    rcases List.mem_cons.mp hx with rfl | hm
    · rw [ite_eq_left rfl, miss _ _ ne, List.append_nil]
    · rw [ite_eq_right (Ne.symm (ne x hm)), List.nil_append]
      exact ih _ (by omega) hm

public theorem memoryFilter (gs : List Slot) (i : Nat) :
    (exportList gs).filter (fun e => e.index == .memory ⟨Convert.idx i⟩) = [] :=
  miss _ _ (by intros; simp [target])

public theorem ordered (ms : List Wasm.MemoryType) (gs : List Slot) (hcap : gs.length ≤ 2^32) :
    Convert.loweredExports (exportCore ms gs) 0 0 = exportList gs := by
  have hr : List.range gs.length = gs.zipIdx.map Prod.snd := by
    rw [List.range_eq_range', List.zipIdx_map_snd]
  simp only [Convert.loweredExports, exportCore, core, List.length_map, List.length_nil, List.range_zero,
    List.map_nil, List.foldl_nil, List.nil_append, List.append_nil, List.flatMap_append,
    List.flatMap_map, Nat.zero_add, memoryFilter, hr]
  have empty (xs : List Nat) : xs.flatMap (fun _ => ([] : List Wasm.Export)) = [] := by
    induction xs <;> simp_all
  rw [empty, List.nil_append]
  exact List.flatMap_congr (exportLookup gs 0 (by simpa using hcap))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations
