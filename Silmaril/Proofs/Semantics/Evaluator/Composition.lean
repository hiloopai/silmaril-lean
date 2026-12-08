module

import Silmaril.Semantics.Evaluator.Defs

/-!
# Composition proofs for evaluator morphisms

Proves that total and partial morphisms compose: function composition for
total, Kleisli bind for partial.
-/

namespace Silmaril.Semantics.Evaluator.Proofs.Evaluator

variable {Stmt : Type*} {S S' S'' : Type*} {E E' E'' : Type*} {R R' R'' : Type*}

/-! ## mapPartial composition -/

/-- `mapPartial` with Kleisli-composed component maps equals sequential
`mapPartial` application. -/
theorem mapPartial_comp
    (fS : S → Option S') (fE : E → Option E') (fR : R → Option R')
    (gS : S' → Option S'') (gE : E' → Option E'') (gR : R' → Option R'')
    (o : EvalOutcome S E R) :
    (o.mapPartial fS fE fR).mapPartial gS gE gR =
      o.mapPartial (fun s => (fS s).bind gS) (fun e => (fE e).bind gE)
        (fun r => (fR r).bind gR) := by
  cases o with
  | ub => rfl
  | error e =>
    simp only [EvalOutcome.mapPartial]
    cases fE e <;> rfl
  | ok s r =>
    simp only [EvalOutcome.mapPartial]
    cases fS s <;> cases fR r <;> simp [EvalOutcome.mapPartial, Option.bind]

/-! ## Total composition -/

theorem totalHom_comp
    {a : StmtEval Stmt S E R} {b : StmtEval Stmt S' E' R'} {c : StmtEval Stmt S'' E'' R''}
    {fS : S → S'} {fE : E → E'} {fR : R → R'}
    {gS : S' → S''} {gE : E' → E''} {gR : R' → R''}
    (h₁ : TotalHom a b fS fE fR) (h₂ : TotalHom b c gS gE gR) :
    TotalHom a c (gS ∘ fS) (gE ∘ fE) (gR ∘ fR) :=
  ⟨fun stmt s => by
    rw [← EvalOutcome.mapTotal_comp]
    rw [h₁.comm]
    exact h₂.comm stmt (fS s)⟩

/-! ## Partial composition -/

theorem partialHom_comp
    {a : StmtEval Stmt S E R} {b : StmtEval Stmt S' E' R'} {c : StmtEval Stmt S'' E'' R''}
    {fS : S → Option S'} {fE : E → Option E'} {fR : R → Option R'}
    {gS : S' → Option S''} {gE : E' → Option E''} {gR : R' → Option R''}
    (h₁ : PartialHom a b fS fE fR) (h₂ : PartialHom b c gS gE gR) :
    PartialHom a c (fun s => (fS s).bind gS) (fun e => (fE e).bind gE)
      (fun r => (fR r).bind gR) :=
  ⟨fun stmt s s'' hs => by
    obtain ⟨s', hfs, hgs⟩ := Option.bind_eq_some_iff.mp hs
    rw [← mapPartial_comp]
    rw [h₁.comm stmt s s' hfs, h₂.comm stmt s' s'' hgs]⟩

end Silmaril.Semantics.Evaluator.Proofs.Evaluator
