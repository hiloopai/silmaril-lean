module

import Silmaril.Semantics.Evaluator.Category.Defs

/-!
# Embedding proofs: total → partial, fixed → varying

Proves that total morphisms embed into partial morphisms via `some ∘ f`,
and that combined total morphisms embed into combined partial morphisms.
-/

namespace Silmaril.Semantics.Evaluator.Category.Proofs

variable {Stmt Stmt' : Type*} {S S' : Type*} {E E' : Type*}
  {Q Q' : Type*} {R R' : Type*}

theorem totalHom_toPartial
    {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {fS : S → S'} {fE : E → E'} {fQ : Q → Q'} {fR : R → R'}
    (h : TotalHom a b fS fE fQ fR) (flatReason : Q') :
    PartialHom a b (some ∘ fS) (some ∘ fE) fQ (some ∘ fR) flatReason :=
  ⟨fun stmt s s' hs => by
    have : fS s = s' := Option.some.inj hs
    subst this
    rw [← EvalOutcome.mapTotal_as_mapPartial]
    exact h.comm stmt s⟩

theorem combinedTotalHom_toPartial
    {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt' S' E' Q' R'}
    {fStmt : Stmt → Stmt'} {fS : S → S'} {fE : E → E'} {fQ : Q → Q'}
    {fR : R → R'}
    (h : CombinedTotalHom a b fStmt fS fE fQ fR) (flatReason : Q') :
    CombinedPartialHom a b (some ∘ fStmt) (some ∘ fS) (some ∘ fE) fQ
      (some ∘ fR) flatReason :=
  ⟨fun stmt stmt' s s' hstmt hs => by
    have := Option.some.inj hstmt
    have := Option.some.inj hs
    subst_vars
    rw [← EvalOutcome.mapTotal_as_mapPartial]
    exact h.comm stmt s⟩

end Silmaril.Semantics.Evaluator.Category.Proofs
