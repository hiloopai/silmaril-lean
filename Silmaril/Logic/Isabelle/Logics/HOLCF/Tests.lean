module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Thms

@[expose] public section

/-! # Formulas for testing the guards on HOLCF rules -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF.Examples

open HOLLight Syntax OmegaCompletePartialOrder
open scoped Isabelle.HOL.Quotation

universe u

/-- Fixrec.fix_id in the recursive binder notation. -/
def fixId : HOL.Shallow.Quote.{u} signature [] (fun M _ _ _ _ =>
    (read M).fix ((read M).abs id) = (read M).bottom) :=
  isa%[signature | (μ x. x) ≡ ⊥]

/-- Drop only the admissibility hypothesis of fix_ind. -/
def unguardedInd : HOL.Shallow.Quote.{0} signature [] (fun M _ _ _ _ =>
    ∀ F (P : Model.domain M → Carrier.bool), Carrier.Truth (P (read M).bottom) →
      (∀ x, Carrier.Truth (P x) → Carrier.Truth (P ((read M).rep F x))) →
      Carrier.Truth (P ((read M).fix F))) :=
  isa%[signature | ⋀F :: ‹C, wfC› P :: ‹pred, wfPred›.
    P ⊥ ⟹ (⋀x :: ‹D, wfD›. P x ⟹ P (F · x)) ⟹ P (‹fix› F)]

/-- Try replacing the continuity hypothesis of beta_cfun by monotonicity. -/
def monotoneBeta : HOL.Shallow.Quote.{0} signature [] (fun M _ _ _ _ =>
    ∀ f, (∀ x y, (read M).le x y → (read M).le (f x) (f y)) →
      ∀ x, (read M).rep ((read M).abs f) x = f x) :=
  isa%[signature | ⋀f :: ‹endo, wfEndo›.
    (⋀x y :: ‹D, wfD›. x ⊑ y ⟹ f x ⊑ f y) ⟹ (⋀x :: ‹D, wfD›. ‹Syntax.abs› f · x ≡ f x)]

/-- The domain of vertical naturals, with successor extended by ∞ ↦ ∞. -/
noncomputable def successor : ℕ∞ →𝒄 ℕ∞ where
  toFun x := x + 1
  monotone' _ _ h := add_le_add_left h 1
  map_ωSup' c := ENat.iSup_add (fun i => c i)

noncomputable def omegaModel : NativeModel.{0} signature :=
  ⟨domainModel ℕ∞, domainModel_interprets ℕ∞⟩

/-- A HOL interpretation that assigns bottom to every fixed point. -/
noncomputable def badFix : HOLLight.Model.{0} signature.sig :=
  write ⟨ℕ∞, ⟨⊥⟩⟩ ⟨ℕ∞ →𝒄 ℕ∞, ⟨⊥⟩⟩ { standard ℕ∞ with fix := fun _ => ⊥ }

end Silmaril.Logic.Isabelle.Logics.HOLCF.Examples
