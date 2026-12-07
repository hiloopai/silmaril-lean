module

public import Silmaril.Cerberus.Bmc.SCClock.Defs
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

public section

namespace Silmaril.Proofs.Cerberus.Bmc.SCClock

open Silmaril.Cerberus.Bmc
open Silmaril.Cerberus.Bmc.SCClock

variable {n : Nat}

private theorem le_upper (xs : List Int) (x : Int) (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    change x ≤ max a (as.foldr max 0)
    rcases h with rfl | h
    · exact Int.le_max_left ..
    · exact Int.le_trans (ih h) (Int.le_max_right ..)

theorem valid_complete (event : Fin n → ConcreteRC11.Event) (active keep : Fin n → Bool)
    (prior : Fin n → Int)
    (h : DistinctOn (fun a => eligible event active a && keep a) prior) :
    Valid event active (complete event active keep prior) := by
  intro a b ha hb hab
  let top := ((Cat.vertices n).map prior).foldr max 0
  have upper (i : Fin n) : prior i ≤ top :=
    le_upper _ _ (List.mem_map.mpr ⟨i, Cat.mem_vertices i, rfl⟩)
  have hidx : a.val ≠ b.val := fun e => hab (Fin.ext e)
  cases ka : keep a <;> cases kb : keep b <;> simp [complete, ha, hb, ka, kb]
  · omega
  · have := upper b; omega
  · have := upper a; omega
  · exact h a b (by simp [ha, ka]) (by simp [hb, kb]) hab

theorem exists_iff (event : Fin n → ConcreteRC11.Event) (active keep : Fin n → Bool)
    (prior : Fin n → Int) :
    (∃ clock, Valid event active clock ∧
      ∀ a, eligible event active a = false ∨ keep a = true → clock a = prior a) ↔
      DistinctOn (fun a => eligible event active a && keep a) prior := by
  constructor
  · rintro ⟨clock, valid, retain⟩ a b ha hb hne
    obtain ⟨ha, ka⟩ := Bool.and_eq_true_iff.mp ha
    obtain ⟨hb, kb⟩ := Bool.and_eq_true_iff.mp hb
    simpa [retain a (.inr ka), retain b (.inr kb)] using valid a b ha hb hne
  · intro h
    refine ⟨complete event active keep prior, valid_complete event active keep prior h, ?_⟩
    rintro a (ha | ka) <;> simp [complete, *]

end Silmaril.Proofs.Cerberus.Bmc.SCClock
