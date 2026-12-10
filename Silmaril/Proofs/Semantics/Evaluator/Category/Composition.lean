module

import Silmaril.Semantics.Evaluator.Category.Defs

/-!
# Composition proofs for evaluator hom predicates

Proves that total and partial hom predicates compose: function composition for
total, Kleisli bind for partial.  The arrow-structure composition (`TotalArrow.comp`,
`PartialArrow.comp`) is defined in `Defs.lean`; these proofs serve the
predicate-form interface (`TotalHom`, `PartialHom`).
-/

namespace Silmaril.Semantics.Evaluator.Category.Proofs

variable {Stmt : Type*} {S S' S'' : Type*} {E E' E'' : Type*}
  {Q Q' Q'' : Type*} {R R' R'' : Type*}

/-! ## Total composition -/

theorem totalHom_comp
    {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {c : StmtEval Stmt S'' E'' Q'' R''}
    {fS : S → S'} {fE : E → E'} {fQ : Q → Q'} {fR : R → R'}
    {gS : S' → S''} {gE : E' → E''} {gQ : Q' → Q''} {gR : R' → R''}
    (h₁ : TotalHom a b fS fE fQ fR) (h₂ : TotalHom b c gS gE gQ gR) :
    TotalHom a c (gS ∘ fS) (gE ∘ fE) (gQ ∘ fQ) (gR ∘ fR) :=
  ⟨fun stmt s => by
    rw [← EvalOutcome.mapTotal_comp]
    rw [h₁.comm]
    exact h₂.comm stmt (fS s)⟩

/-! ## Partial composition -/

theorem partialHom_comp
    {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {c : StmtEval Stmt S'' E'' Q'' R''}
    {fS : S → Option S'} {fE : E → Option E'} {fQ : Q → Q'} {fR : R → Option R'}
    {gS : S' → Option S''} {gE : E' → Option E''} {gQ : Q' → Q''} {gR : R' → Option R''}
    {flatReason : Q'} {flatReason' : Q''}
    (h₁ : PartialHom a b fS fE fQ fR flatReason)
    (h₂ : PartialHom b c gS gE gQ gR flatReason') :
    PartialHom a c (fun s => (fS s).bind gS) (fun e => (fE e).bind gE)
      (gQ ∘ fQ) (fun r => (fR r).bind gR) flatReason' :=
  ⟨fun stmt s s'' hs => by
    obtain ⟨s', hfs, hgs⟩ := Option.bind_eq_some_iff.mp hs
    rw [← EvalOutcome.mapPartial_comp]
    rw [h₁.comm stmt s s' hfs, h₂.comm stmt s' s'' hgs]⟩

end Silmaril.Semantics.Evaluator.Category.Proofs
