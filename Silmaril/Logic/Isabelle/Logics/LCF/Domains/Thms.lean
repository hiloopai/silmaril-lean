module

public import Silmaril.Logic.Isabelle.Logics.LCF.Domains.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LCF.Domains.Sum

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.LCF

open OmegaCompletePartialOrder
variable {A B C : DomainCat.{0}}

theorem inl_continuous : ωScottContinuous (inl : A → StrictSum A B) :=
  Proofs.Logic.Isabelle.Logics.LCF.inl_continuous

theorem inr_continuous : ωScottContinuous (inr : B → StrictSum A B) :=
  Proofs.Logic.Isabelle.Logics.LCF.inr_continuous

theorem exhaustion (z : StrictSum A B) :
    z = ⊥ ∨ (∃ x, x ≠ ⊥ ∧ z = inl x) ∨ (∃ y, y ≠ ⊥ ∧ z = inr y) :=
  Proofs.Logic.Isabelle.Logics.LCF.exhaustion z

theorem when_continuous : ωScottContinuous (whenFun : WhenInput A B C → C) :=
  Proofs.Logic.Isabelle.Logics.LCF.when_continuous

variable (f : A →𝒄 C) (g : B →𝒄 C)

theorem when_bot : whenFun (f, g, ⊥) = ⊥ := by
  change (whenFun (f, g, inl ⊥)) = ⊥
  simp [whenFun, inl]

theorem when_inl {x : A} (h : x ≠ ⊥) : whenFun (f, g, inl x) = f x := by simp [whenFun, inl, h]

theorem when_inr {y : B} (h : y ≠ ⊥) : whenFun (f, g, inr y) = g y := by simp [whenFun, inr, h]

end Silmaril.Logic.Isabelle.Logics.LCF
