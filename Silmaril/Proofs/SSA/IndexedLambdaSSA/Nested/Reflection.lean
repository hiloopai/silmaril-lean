module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Execution
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Machine

/-! # An infinite resumption run cannot be produced by operand administration -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA.Nested
open LambdaSSA.Resumption
open LambdaSSA.Semantics (Config Env Diverges)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w}
  {I : Φ → Value α → σ → Value α → σ → Prop}
  {a b : Control α Φ} {env : Env α} {s : σ}

private theorem after_admin (h : Forever I a s) (k : Admin a b) : Forever I b s := by
  obtain ⟨_, _, step, rest⟩ := unfold_run h
  cases step with
  | admin d => exact d.deterministic k ▸ rest
  | instruction => cases k

private theorem value_step {v : Value α} {k : TermCont α Φ} (h : Forever I (.value v k) s) :
    ∃ c, Admin (.value v k) c ∧ Forever I c s := by
  obtain ⟨_, _, step, rest⟩ := unfold_run h
  cases step with | admin step => exact ⟨_, step, rest⟩

/-- Operands are finite. Even with arbitrary nondeterministic atomic
replies an infinite run must get through the operand to its stack. -/
private theorem peel {t : LambdaSSA.Tm Φ} {k : TermCont α Φ} (h : Forever I (.term env t k) s) :
    ∃ v m, LambdaSSA.Semantics.Tm.Eval I env t s v m ∧ Forever I (.value v k) m := by
  induction t generalizing env s k with
  | var => exact ⟨_, _, .var, after_admin h .var⟩
  | unit => exact ⟨_, _, .unit, after_admin h .unit⟩
  | op _ _ ih =>
    obtain ⟨_, _, a, rest⟩ := ih (after_admin h .op)
    obtain ⟨_, _, step, next⟩ := unfold_run (after_admin rest .request)
    obtain ⟨_, rfl, call⟩ := step.from_request
    exact ⟨_, _, .op a call, next⟩
  | inl _ ih =>
    obtain ⟨_, _, a, rest⟩ := ih (after_admin h .inl)
    exact ⟨_, _, .inl a, after_admin rest .injectLeft⟩
  | inr _ ih =>
    obtain ⟨_, _, a, rest⟩ := ih (after_admin h .inr)
    exact ⟨_, _, .inr a, after_admin rest .injectRight⟩
  | pair _ _ l r =>
    obtain ⟨_, _, a, rest⟩ := l (after_admin h .pair)
    obtain ⟨_, _, b, next⟩ := r (after_admin rest .pairLeft)
    exact ⟨_, _, .pair a b, after_admin next .pairRight⟩
  | let₁ _ _ l r =>
    obtain ⟨_, _, a, rest⟩ := l (after_admin h .let₁)
    obtain ⟨_, _, b, next⟩ := r (after_admin rest .bind₁)
    exact ⟨_, _, .let₁ a b, next⟩
  | let₂ _ _ l r =>
    obtain ⟨_, _, a, rest⟩ := l (after_admin h .let₂)
    obtain ⟨_, step, next⟩ := value_step rest
    cases step with
    | bind₂ =>
      obtain ⟨_, _, b, tail⟩ := r next
      exact ⟨_, _, .let₂ a b, tail⟩
  | case _ _ _ ih l r =>
    obtain ⟨_, _, a, rest⟩ := ih (after_admin h .case)
    obtain ⟨_, step, next⟩ := value_step rest
    cases step with
    | caseLeft =>
      obtain ⟨_, _, b, tail⟩ := l next
      exact ⟨_, _, .case_inl a b, tail⟩
    | caseRight =>
      obtain ⟨_, _, b, tail⟩ := r next
      exact ⟨_, _, .case_inr a b, tail⟩
  | abort _ ih =>
    obtain ⟨_, _, _, rest⟩ := ih (after_admin h .abort)
    obtain ⟨_, step, _⟩ := value_step rest
    cases step

/-- There is an infinite run with an outer stack, but no finite
result can hand control back to that stack and run forever there. -/
private def stays (I : Φ → Value α → σ → Value α → σ → Prop) : Config α Φ σ → Prop
  | .region env r s => ∃ k, Forever I (.region env r k) s ∧
      ∀ i v m, LambdaSSA.Semantics.Region.Eval I env r s i v m → ¬ Forever I (.branch i v k) m
  | .follow env rs i v s => ∃ k, Forever I (.branch i v (.cfg env _ rs k)) s ∧
      ∀ j y m, LambdaSSA.Semantics.Region.Follow I env rs i v s j y m → ¬ Forever I (.branch j y k) m

private theorem advance (c : Config α Φ σ) (h : stays I c) :
    LambdaSSA.Semantics.DivergenceStep I (stays I) c := by
  cases c with
  | region env r s =>
    obtain ⟨k, run, no⟩ := h
    cases r with
    | br =>
      obtain ⟨_, _, a, tail⟩ := peel (after_admin run .regionBr)
      exact (no _ _ _ (.br a) (after_admin tail .branch)).elim
    | let₁ =>
      obtain ⟨_, _, a, tail⟩ := peel (after_admin run .regionLet₁)
      exact .let₁ a ⟨k, after_admin tail .regionBind₁, fun _ _ _ b => no _ _ _ (.let₁ a b)⟩
    | let₂ =>
      obtain ⟨_, _, a, tail⟩ := peel (after_admin run .regionLet₂)
      obtain ⟨_, step, rest⟩ := value_step tail
      cases step with
      | regionBind₂ => exact .let₂ a ⟨k, rest, fun _ _ _ b => no _ _ _ (.let₂ a b)⟩
    | case =>
      obtain ⟨_, _, a, tail⟩ := peel (after_admin run .regionCase)
      obtain ⟨_, step, rest⟩ := value_step tail
      cases step with
      | regionLeft => exact .case_inl a ⟨k, rest, fun _ _ _ b => no _ _ _ (.case_inl a b)⟩
      | regionRight => exact .case_inr a ⟨k, rest, fun _ _ _ b => no _ _ _ (.case_inr a b)⟩
    | cfg e n rows =>
      by_cases ret : ∃ i v m, LambdaSSA.Semantics.Region.Eval I env e s i v m ∧
          Forever I (.branch i v (.cfg env n rows k)) m
      · obtain ⟨_, _, _, jump, tail⟩ := ret
        exact .cfg_follow jump ⟨k, tail, fun _ _ _ b => no _ _ _ (.cfg jump b)⟩
      · exact .cfg_entry ⟨_, after_admin run .cfg, fun i v m a tail => ret ⟨i, v, m, a, tail⟩⟩
  | @follow env n rs i v s =>
    obtain ⟨k, run, no⟩ := h
    by_cases hi : i < n
    · by_cases ret : ∃ j x m, LambdaSSA.Semantics.Region.Eval I (LambdaSSA.Semantics.extend env v)
          (rs ⟨i, hi⟩) s j x m ∧ Forever I (.branch j x (.cfg env n rs k)) m
      · obtain ⟨_, _, _, jump, tail⟩ := ret
        exact .follow_next hi jump ⟨k, tail, fun _ _ _ b => no _ _ _ (.step hi jump b)⟩
      · exact .follow_body hi ⟨_, after_admin run (.follow hi), fun j x m a tail => ret ⟨j, x, m, a, tail⟩⟩
    · have out := Nat.le_of_not_gt hi
      exact (no _ _ _ (.exit out) (after_admin run (.exit out))).elim

theorem from_machine {r : LambdaSSA.Region Φ} (h : Forever I (startRegion env r) s) :
    Diverges I (.region env r s) := by
  refine Diverges.coinduct (stays I) advance ⟨.halt, h, ?_⟩
  intro _ _ _ _ tail
  obtain ⟨_, _, step, _⟩ := unfold_run tail
  exact Step.not_doneRegion step

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested
