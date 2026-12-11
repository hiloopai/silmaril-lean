module

public import Silmaril.Logic.Isabelle.Logics.LCF.Language.Laws
import Silmaril.Proofs.Logic.Isabelle.Logics.LCF.Language.Soundness

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.LCF

open OmegaCompletePartialOrder Silmaril.Semantics.Domain

theorem law_sound (M : Model) {g} (ρ : M.D g) {p : Form g} (h : Law p) : holds M p ρ :=
  Proofs.Logic.Isabelle.Logics.LCF.law_sound M ρ h

/-- On every pointed ω-cpo the two LCF recursion laws characterize the native Kleene fixed point. -/
theorem fixedPoint_iff (A : DomainCat.{0}) (f : A →𝒄 A) (z : A) :
    (f z = z ∧ ∀ P : Set A, ChainClosed P → ⊥ ∈ P → (∀ x ∈ P, f x ∈ P) → z ∈ P) ↔
      z = fix f :=
  Proofs.Logic.Isabelle.Logics.LCF.fixedPoint_iff A f z

theorem least_FIX (M : Model) {g a} (ρ : M.D g) (f : Tm g (.arr a a)) (t : Tm g a) :
    holds M (.eq (.app f t) t) ρ → holds M (.less (.fix f) t) ρ :=
  fun h => fix_le (f := denote M f ρ) h.le

/-- A model with a non-flat infinite parameter type. -/
noncomputable def standard : Model where
  types _ := .of ℕ∞
  par _ _ := ⊥
  pred _ _ _ := False

end Silmaril.Logic.Isabelle.Logics.LCF
