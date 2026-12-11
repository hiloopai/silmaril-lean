module

public import Silmaril.Calculi.ForspControlCategory.Examples.Defs

public section
namespace Silmaril.Calculi.ForspControlCategory.Examples.Proofs

open ForspControl
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval Follow)

variable {α W : Type} {input : Env α} {instr : Instr α Bool W}

theorem bounded_split : Bounded input instr Examples.split 2 := by
  intro i x s k v t h
  cases h with
  | case_inl _ h | case_inr _ h => cases h; decide

theorem bounded_finish : Bounded input instr finish 1 := by
  intro i x s k v t h
  unfold finish at h
  split at h <;> cases h <;> decide

private theorem no_exit {n k l : Nat} {b : Fin n → Region Bool} {x v s t}
    (h : Follow instr input b k x s l v t)
    (localOnly : ∀ i, b i = .br 0 (.var 0)) (inside : k < n) : False := by
  induction h using Follow.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | br | let₁ | let₂ | case_inl | case_inr | cfg => trivial
  | exit outside => omega
  | step _ block _ _ ih =>
      rw [localOnly] at block
      cases block
      exact ih localOnly (by omega)

theorem spin_no_eval {s k v t} : ¬ Eval instr input spin s k v t := by
  intro h
  cases h with
  | cfg start tail =>
      cases start
      exact no_exit tail (fun _ => rfl) (by decide)

private theorem tick_iff (f : Bool) (x y : Value Nat) (s t k : Nat) :
    ((x, s), (k, y, t)) ∈ choices.behavior (tick f) ↔ k = 1 ∧ choices.instr f x s y t := by
  constructor
  · intro h
    cases h with | br h =>
      cases h with | op h step => cases h; exact ⟨rfl, step⟩
  · rintro ⟨rfl, step⟩
    exact .br (.op .var step)

theorem strict_refinement :
    choices.Sat (.le (tick false) (tick true)) ∧ ¬ choices.Sat (.eq (tick false) (tick true)) := by
  constructor
  · rintro ⟨⟨x, s⟩, ⟨k, y, t⟩⟩ h
    obtain ⟨hk, eq, stay | ⟨bad, _⟩⟩ := (tick_iff false x y s t k).mp h
    · exact (tick_iff true ..).mpr ⟨hk, eq, .inl stay⟩
    · cases bad
  · intro eq
    change choices.behavior (tick false) = choices.behavior (tick true) at eq
    have h := (tick_iff true .unit .unit 0 1 1).mpr ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩
    rw [← eq] at h
    obtain ⟨_, _, bad | ⟨bad, _⟩⟩ := (tick_iff false ..).mp h <;> cases bad

theorem distinct_exits (m : SSA.LambdaRTL.Model Unit Option α) :
    RTL.outcomes m (jump 0) ≠ RTL.outcomes m (jump 1) := by
  intro h
  let σ := fun _ : Unit => m.unit
  have mem : (σ, (0, m.unit, σ)) ∈ RTL.outcomes m (jump 0) :=
    (RTL.mem_outcomes m _ _).mpr ⟨1, rfl⟩
  rw [h] at mem
  obtain ⟨(_ | _), run⟩ := (RTL.mem_outcomes m _ _).mp mem <;> cases run

end Silmaril.Calculi.ForspControlCategory.Examples.Proofs
