module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Tests
import Silmaril.Proofs.Logic.Isabelle.Logics.HOLCF.Tests

@[expose] public section

/-! # HOLCF derivations and countermodels -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF.Examples

open CategoryTheory Institution HOLLight

universe u

/-- The recursive binder applied to the identity denotes bottom in every admitted model. -/
theorem fixId_valid (M : ((rooms.{u} axioms).obj signature).Mod) :
    ((rooms.{u} axioms).obj signature).Sat M fixId.{u}.sentence :=
  Proofs.fixId_valid M

theorem derives_fixBottom :
    (logic.{0} axioms).Derives signature ∅ Derivation.fixBottom.{0}.sentence :=
  Derivation.fixBottomProof.derives

theorem derives_contFixInd :
    (logic.{0} axioms).Derives signature ∅ Derivation.contFixInd.{0}.sentence :=
  Derivation.contFixIndProof.derives

/-- The infinite chain of finite iterates has limit ∞. -/
theorem successor_fix : (standard ℕ∞).fix successor = ⊤ := Proofs.successor_fix

/-- Finiteness holds at bottom and is preserved by successor, but fails at its fix. -/
theorem fails_ind :
    ¬ ((rooms.{0} axioms).obj signature).Sat (expand omegaModel) unguardedInd.sentence :=
  Proofs.fails_ind

/-- The monotone function collapsing finite points to zero cannot be represented. -/
theorem fails_beta :
    ¬ ((rooms.{0} axioms).obj signature).Sat (expand omegaModel) monotoneBeta.sentence :=
  Proofs.fails_beta

theorem not_derives_unguardedInd :
    ¬ (logic.{0} axioms).Derives signature ∅ unguardedInd.sentence :=
  fun d => fails_ind (logic_sound axioms signature ∅ _ d _ (fun _ h => h.elim))

theorem not_derives_monotoneBeta :
    ¬ (logic.{0} axioms).Derives signature ∅ monotoneBeta.sentence :=
  fun d => fails_beta (logic_sound axioms signature ∅ _ d _ (fun _ h => h.elim))

/-- HOL leaves the new declarations unconstrained. -/
theorem badFix_HOL : Discrete.mk (Isabelle.HOL.expand badFix) ∈
    (Pure.room signature).modelsOf (HOL.Native.theory.obj signature) :=
  HOL.Native.expand_models badFix

theorem badFix_not_HOLCF : Discrete.mk (Isabelle.HOL.expand badFix) ∉
    (Pure.room signature).modelsOf (axioms.obj signature) :=
  fun h => Proofs.fails_unfolding (h Rule.fixEq.sentence (.inr ⟨le_rfl, .fixEq, rfl⟩))

theorem hol_lt : HOL.Native.theory < axioms :=
  lt_of_le_of_ne nativeHOL_le fun h => badFix_not_HOLCF (h ▸ badFix_HOL)

/-- At fixed signatures the new symbol values matter. -/
theorem not_isIso_fromNativeHOL : ¬ IsIso fromNativeHOL.{0} := by
  intro h
  have e := (AxiomFamily.isIso_comorphism_iff Pure.inst.{0} nativeHOL_le).mp h
  exact badFix_not_HOLCF (((AxiomFamily.semanticClosure_eq_iff Pure.inst.{0} _ _).mp e signature).le badFix_HOL)

end Silmaril.Logic.Isabelle.Logics.HOLCF.Examples
