module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Defs

/-! Pointer walks from one root in Neel Krishnaswami's standard heap. -/

@[expose] public section
namespace SSA.RootedMeet.Proofs

open Nom BasePreservation.Visibility
open Relation (ReflTransGen)
variable {N : Type} {x i : N} {p : Heap N}

abbrev Walk (w : Heap N) (a b : N) :=
  ReflTransGen (fun i j => w.val i = some (.name j)) a b

theorem reach_iff : Reachable {x} p i ↔ Walk p x i := by
  change (∃ a ∈ ({x} : Finset N), Walk p a i) ↔ Walk p x i
  simp

theorem rename_value (π : FinPerm N) {v : Val N} (h : p.val i = some v) :
    (π • p).val (π i) = some (π • v) := by
  rw [Heap.smul_val, FinPerm.inv_apply_self, h]
  rfl

theorem reach_smul (π : FinPerm N) (h : Reachable {x} p i) : Reachable {π x} (π • p) (π i) := by
  rw [reach_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hop ih => exact ih.tail (rename_value π hop)

end SSA.RootedMeet.Proofs
