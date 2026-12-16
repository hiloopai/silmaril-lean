module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Outcomes
public import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Expansion
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Operand

/-! # State-sensitive adequacy, including captured continuations and abort -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested

open Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Nested Silmaril.Isotope
open Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite Silmaril.SSA.IndexedLambdaSSA.Flat.Faults
open LambdaSSA.Semantics (Env extend)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {b : Nat} {p : Profile}
  (I : Φ → Value α → σ → Value α → σ → Prop)
  (F : Φ → Value α → σ → σ → Prop) (D : Φ → Value α → σ → Prop)

local notation "O" => runs I F D
local notation "N" => native I F D

theorem next_native (env : Env α) (e : LambdaSSA.Region Φ) (rs : Fin b → LambdaSSA.Region Φ) (s : σ) :
    Outcomes.next (N env e) (fun i x => N (extend env x) (rs i)) s = Next I env e rs s := by
  funext x y
  cases x <;> cases y <;> rfl

private theorem graph_native (env : Env α) (e : LambdaSSA.Region Φ) (rs : Fin b → LambdaSSA.Region Φ) :
    Outcomes.graph (N env e) (fun i x => N (extend env x) (rs i)) = N env (.cfg e b rs) := by
  have atEq (s : σ) (P : Outcomes σ (Jump α) → σ → Prop) (x : Point α σ) :
      Outcomes.atPoint (N env e) (fun i a => N (extend env a) (rs i)) s P x =
        At env e rs s (fun ρ r m => P (N ρ r) m) x := by cases x <;> rfl
  ext <;> simp only [Outcomes.graph, next_native, atEq]
  · exact cfg_eval_iff.symm
  · exact cfg_fault_iff.symm
  · exact Silmaril.SSA.IndexedLambdaSSA.Nested.cfg_diverges_iff.symm

theorem code_outcomes (env : Env α) (r : LambdaSSA.Region Φ) : code O env r = N env r := by
  induction r generalizing env with
  | cfg e b rs he hb =>
    simp only [code, he, hb]
    exact graph_native I F D env e rs
  | br i a =>
    simp only [code, term_outcomes]
    ext s j t <;> simp only [runs, Outcomes.bind, Outcomes.ret, operand, native,
      and_false, exists_false, or_false]
    · cases j
      constructor
      · rintro ⟨_, _, h, eq, rfl⟩; cases eq; exact .br h
      · intro h; cases h with | br h => exact ⟨_, _, h, rfl, rfl⟩
    · constructor
      · exact .br
      · intro h; cases h; assumption
    · constructor
      · exact fun h => .fold (.br h)
      · intro h; cases h.unfold with
        | br h => exact h
        | core h => cases h
  | let₁ a r hr =>
    simp only [code, term_outcomes, hr]
    ext <;> simp only [runs, Outcomes.bind, operand, native]
    · constructor
      · rintro ⟨_, _, h, k⟩; exact .let₁ h k
      · intro h; cases h with | let₁ h k => exact ⟨_, _, h, k⟩
    · constructor
      · rintro (h | ⟨_, _, h, k⟩)
        · exact .let₁_arg h
        · exact .let₁_body h k
      · intro h; cases h with
        | let₁_arg h => exact .inl h
        | let₁_body h k => exact .inr ⟨_, _, h, k⟩
    · constructor
      · rintro (h | ⟨_, _, h, k⟩)
        · exact .fold (.let₁_arg h)
        · exact .fold_core (.let₁ h k)
      · intro h; cases h.unfold with
        | let₁_arg h => exact .inl h
        | core h => cases h with | let₁ h k => exact .inr ⟨_, _, h, k⟩
  | let₂ a r hr =>
    simp only [code, term_outcomes, hr]
    ext <;> simp only [runs, Outcomes.bind, operand, native]
    · constructor
      · rintro ⟨x, _, h, k⟩
        cases x <;> first | exact .let₂ h k | exact False.elim k
      · intro h; cases h with | let₂ h k => exact ⟨_, _, h, k⟩
    · constructor
      · rintro (h | ⟨x, _, h, k⟩)
        · exact .let₂_arg h
        · cases x <;> first | exact .let₂_body h k | exact False.elim k
      · intro h; cases h with
        | let₂_arg h => exact .inl h
        | let₂_body h k => exact .inr ⟨_, _, h, k⟩
    · constructor
      · rintro (h | ⟨x, _, h, k⟩)
        · exact .fold (.let₂_arg h)
        · cases x <;> first | exact .fold_core (.let₂ h k) | exact False.elim k
      · intro h; cases h.unfold with
        | let₂_arg h => exact .inl h
        | core h => cases h with | let₂ h k => exact .inr ⟨_, _, h, k⟩
  | case a l r hl hr =>
    simp only [code, term_outcomes, hl, hr]
    ext <;> simp only [runs, Outcomes.bind, operand, native]
    · constructor
      · rintro ⟨x, _, h, k⟩
        cases x <;> first | exact .case_inl h k | exact .case_inr h k | exact False.elim k
      · intro h; cases h with
        | case_inl h k | case_inr h k => exact ⟨_, _, h, k⟩
    · constructor
      · rintro (h | ⟨x, _, h, k⟩)
        · exact .case_arg h
        · cases x <;> first | exact .case_inl h k | exact .case_inr h k | exact False.elim k
      · intro h; cases h with
        | case_arg h => exact .inl h
        | case_inl h k | case_inr h k => exact .inr ⟨_, _, h, k⟩
    · constructor
      · rintro (h | ⟨x, _, h, k⟩)
        · exact .fold (.case_arg h)
        · cases x <;> first
          | exact .fold_core (.case_inl h k)
          | exact .fold_core (.case_inr h k)
          | exact False.elim k
      · intro h; cases h.unfold with
        | case_arg h => exact .inl h
        | core h => cases h with
          | case_inl h k | case_inr h k => exact .inr ⟨_, _, h, k⟩

theorem graph_of_no_return (e : Outcomes σ (Jump α)) (rs : Fin b → Value α → Outcomes σ (Jump α))
    (h : ∀ s x t, ¬ e.returns s x t) : Outcomes.graph e rs = e := by
  have dead (s : σ) (y : Point α σ) : ¬ Outcomes.next e rs s .entry y := by
    cases y with
    | entry => exact id
    | block => exact fun step => h _ _ _ step.2
  have reach (s : σ) (x : Point α σ) : Reach (Outcomes.next e rs s) x ↔ x = .entry := by
    constructor
    · intro k
      induction k with
      | refl => rfl
      | tail _ step ih => rw [ih] at step; exact (dead _ _ step).elim
    · rintro rfl; exact .refl
  have finite (s : σ) : ¬ ∃ path, IsPath (Outcomes.next e rs s) path := by
    rintro ⟨_, start, steps⟩
    exact dead _ _ (start ▸ steps 0)
  ext <;> simp [Outcomes.graph, finite, reach, Outcomes.atPoint, h]

private theorem empty_run (env : Env α) (a : LambdaSSA.Tm Φ) :
    code O env (.cfg (.br 0 (.abort a)) 1 (fun _ => .br 0 .unit)) =
      (runs I F D).thenDo (term O env a) fun _ => (runs I F D).stuck := by
  simp only [code, term, runs]
  rw [graph_of_no_return]
  · ext <;> simp [Outcomes.bind, Outcomes.stuck]
  · simp [Outcomes.bind, Outcomes.stuck]

theorem expr_eq (env : Env α) (a : Expr p Φ) :
    (runs I F D).expr env a = operand I F D env a.expand :=
  (term_expand O Outcomes.ret_bind a).symm.trans (term_outcomes I F D env _)

theorem region_eq (env : Env α) (r : Region p Φ) :
    (runs I F D).region env r = native I F D env r.expand :=
  (code_expand O Outcomes.ret_bind (empty_run I F D) r).symm.trans (code_outcomes I F D env _)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested
