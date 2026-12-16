module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Transport

/-! # The constructor inclusions reflect typing on their images -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Surface

open Silmaril.Isotope Morphism

variable {τ ν Φ : Type*} [TypeFormers τ] [DecidableEq ν] [HasTy Φ τ]
  {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {A : τ}

theorem caseIter {a : LetCase.LocallyNameless.Tm ν Φ n}
    (h : LetIter.LocallyNameless.HasType Φ Γ β (CaseIter.embed a) A) :
    LetCase.LocallyNameless.HasType Φ Γ β a A := by
  induction a generalizing A <;> cases h <;> constructor <;> first | assumption | apply_rules

theorem seqCase {a : LetSeq.LocallyNameless.Tm ν Φ n}
    (h : LetCase.LocallyNameless.HasType Φ Γ β (SeqCase.embed a) A) :
    LetSeq.LocallyNameless.HasType Φ Γ β a A := by
  induction a generalizing A <;> cases h <;> constructor <;> first | assumption | apply_rules

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Surface
