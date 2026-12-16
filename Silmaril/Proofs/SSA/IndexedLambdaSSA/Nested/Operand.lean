module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Outcomes
public import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Expansion

/-! # Adequacy of the operand fold for all three native judgments -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested

open Silmaril.SSA.IndexedLambdaSSA.Nested Silmaril.Isotope
open LambdaSSA.Semantics (Env extend)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w}
  (I : Φ → Value α → σ → Value α → σ → Prop)
  (F : Φ → Value α → σ → σ → Prop) (D : Φ → Value α → σ → Prop)

local notation "O" => runs I F D
local notation "T" => operand I F D

theorem term_outcomes (env : Env α) (a : LambdaSSA.Tm Φ) : term O env a = T env a := by
  induction a generalizing env with
  | var i | unit =>
    ext <;> simp only [term, runs, Outcomes.ret, operand]
    · constructor
      · rintro ⟨rfl, rfl⟩; constructor
      · intro h; cases h; exact ⟨rfl, rfl⟩
    all_goals constructor <;> intro h <;> cases h
  | op f a ih =>
    simp only [term, ih]
    ext <;> simp only [runs, Outcomes.bind, operand]
    · constructor
      · rintro ⟨_, _, h, k⟩; exact .op h k
      · intro h; cases h; exact ⟨_, _, ‹_›, ‹_›⟩
    · constructor
      · rintro (h | ⟨_, _, h, k⟩)
        · exact .op_arg h
        · exact .op_fault h k
      · intro h; cases h with
        | op_arg h => exact .inl h
        | op_fault h k => exact .inr ⟨_, _, h, k⟩
    · constructor
      · rintro (h | ⟨_, _, h, k⟩)
        · exact .op_arg h
        · exact .primitive h k
      · intro h; cases h with
        | op_arg h => exact .inl h
        | primitive h k => exact .inr ⟨_, _, h, k⟩
  | let₁ a b ha hb =>
    simp only [term, ha, hb]
    ext <;> simp only [runs, Outcomes.bind, operand]
    · constructor
      · rintro ⟨_, _, h, k⟩; exact .let₁ h k
      · intro h; cases h; exact ⟨_, _, ‹_›, ‹_›⟩
    all_goals
      constructor
      · rintro (h | ⟨_, _, h, k⟩)
        · exact .let₁_arg h
        · exact .let₁_body h k
      · intro h; cases h with
        | let₁_arg h => exact .inl h
        | let₁_body h k => exact .inr ⟨_, _, h, k⟩
  | let₂ a b ha hb =>
    simp only [term, ha, hb]
    ext <;> simp only [runs, Outcomes.bind, operand]
    · constructor
      · rintro ⟨x, _, h, k⟩
        cases x <;> first | exact .let₂ h k | exact False.elim k
      · intro h; cases h with | let₂ h k => exact ⟨_, _, h, k⟩
    all_goals
      constructor
      · rintro (h | ⟨x, _, h, k⟩)
        · exact .let₂_arg h
        · cases x <;> first | exact .let₂_body h k | exact False.elim k
      · intro h; cases h with
        | let₂_arg h => exact .inl h
        | let₂_body h k => exact .inr ⟨_, _, h, k⟩
  | case a l r ha hl hr =>
    simp only [term, ha, hl, hr]
    ext <;> simp only [runs, Outcomes.bind, operand]
    · constructor
      · rintro ⟨x, _, h, k⟩
        cases x <;> first | exact .case_inl h k | exact .case_inr h k | exact False.elim k
      · intro h; cases h with
        | case_inl h k | case_inr h k => exact ⟨_, _, h, k⟩
    all_goals
      constructor
      · rintro (h | ⟨x, _, h, k⟩)
        · exact .case_arg h
        · cases x <;> first | exact .case_inl h k | exact .case_inr h k | exact False.elim k
      · intro h; cases h with
        | case_arg h => exact .inl h
        | case_inl h k | case_inr h k => exact .inr ⟨_, _, h, k⟩
  | inl a ih | inr a ih =>
    simp only [term, ih]
    ext <;> simp only [runs, Outcomes.bind, Outcomes.ret, operand, and_false, exists_false, or_false]
    · constructor
      · rintro ⟨_, _, h, rfl, rfl⟩; constructor; exact h
      · intro h; cases h; exact ⟨_, _, ‹_›, rfl, rfl⟩
    all_goals
      constructor
      · intro h; constructor; exact h
      · intro h; cases h; assumption
  | abort a ih =>
    simp only [term, ih]
    ext <;> simp only [runs, Outcomes.bind, Outcomes.stuck, operand, and_false, exists_false, or_false]
    · constructor <;> intro h <;> cases h
    all_goals
      constructor
      · intro h; exact .abort_arg h
      · intro h; cases h; assumption
  | pair a b ha hb =>
    simp only [term, ha, hb]
    ext <;> simp only [Operations.pair, runs, Outcomes.bind, Outcomes.ret, operand,
      and_false, exists_false, or_false]
    · constructor
      · rintro ⟨_, _, h, _, _, k, rfl, rfl⟩; exact .pair h k
      · intro h; cases h with | pair h k => exact ⟨_, _, h, _, _, k, rfl, rfl⟩
    all_goals
      constructor
      · rintro (h | ⟨_, _, h, k⟩)
        · exact .pair_left h
        · exact .pair_right h k
      · intro h; cases h with
        | pair_left h => exact .inl h
        | pair_right h k => exact .inr ⟨_, _, h, k⟩

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested
