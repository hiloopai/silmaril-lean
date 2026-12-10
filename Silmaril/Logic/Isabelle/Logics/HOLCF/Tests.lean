module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Thms

@[expose] public section

/-! # Formulas for testing the guards on HOLCF rules -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF.Examples

open HOLLight Syntax OmegaCompletePartialOrder
open HOL.Shallow.Quote (all eq imp trueprop)

local infixl:75 " ⬝ " => HOLLight.Shallow.Quote.app
local infixr:25 " ⟹ᵢ " => imp

/-- Drop only the admissibility hypothesis of fix_ind. -/
def unguardedInd : HOL.Shallow.Quote.{0} signature [] (fun M _ _ _ _ =>
    ∀ F (P : Model.domain M → Carrier.bool), Carrier.Truth (P (read M).bottom) →
      (∀ x, Carrier.Truth (P x) → Carrier.Truth (P ((read M).rep F x))) →
      Carrier.Truth (P ((read M).fix F))) :=
  all wfC (all wfPred (trueprop (var wfPred 0 ⬝ bottom) ⟹ᵢ
    all wfD (trueprop (var wfPred 1 ⬝ var wfD 0) ⟹ᵢ
      trueprop (var wfPred 1 ⬝ (rep ⬝ var wfC 2 ⬝ var wfD 0))) ⟹ᵢ
    trueprop (var wfPred 0 ⬝ (fix ⬝ var wfC 1))))

/-- Try replacing the continuity hypothesis of beta_cfun by monotonicity. -/
def monotoneBeta : HOL.Shallow.Quote.{0} signature [] (fun M _ _ _ _ =>
    ∀ f, (∀ x y, (read M).le x y → (read M).le (f x) (f y)) →
      ∀ x, (read M).rep ((read M).abs f) x = f x) :=
  all wfEndo (all wfD (all wfD (Syntax.le (var wfD 1) (var wfD 0) ⟹ᵢ
    Syntax.le (var wfEndo 2 ⬝ var wfD 1) (var wfEndo 2 ⬝ var wfD 0))) ⟹ᵢ
    all wfD (eq (rep ⬝ (Syntax.abs ⬝ var wfEndo 1) ⬝ var wfD 0) (var wfEndo 1 ⬝ var wfD 0)))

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
