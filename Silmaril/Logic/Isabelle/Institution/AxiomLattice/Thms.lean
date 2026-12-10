module

public import Silmaril.Logic.Isabelle.Institution.AxiomLattice.Defs
public import Silmaril.Logic.Isabelle.Derivation.Lattice.Fibers
import Silmaril.Proofs.Logic.Isabelle.Institution.AxiomLattice.Separation

@[expose] public section

/-! # Semantic order of Isabelle axiom presentations -/

namespace Silmaril.Logic.Isabelle

open CategoryTheory Institution
open Institution.Metatheory (HolSig)

universe u

theorem instancesHom_le_iff (P Q : Set Pure.Formula) :
    instancesHom P ≤ instancesHom Q ↔
      ∀ (S : HolSig) (φ : Pure.Sentence S), φ.val ∈ P → φ.val ∈ Q := Iff.rfl

theorem instancesHom_singleton_obj {S : HolSig} (φ : Pure.Sentence S) :
    (instancesHom {φ.val}).obj S = {φ} :=
  Set.ext fun _ => Subtype.ext_iff.symm

theorem admitted_singleton_iff {S : HolSig} (M : Pure.Model.{u} S) (φ : Pure.Sentence S) :
    Discrete.mk M ∈ AxiomFamily.admitted Pure.inst.{u} S (instancesHom {φ.val}) ↔
      Pure.Valid M φ :=
  ⟨fun h => h φ rfl, fun h ψ e => (show ψ = φ from Subtype.ext e).symm ▸ h⟩

/-- Soundness bounds syntactic consequences by a join of two closed theories. -/
theorem derives_mem_sup (A : Axioms) (S : HolSig) (Γ : Set (Pure.Sentence S)) (φ : Pure.Sentence S)
    (d : (logic.{u} A).Derives S Γ φ) :
    φ ∈ (AxiomFamily.generatedTheory Pure.inst.{u} S A ⊔ Theory.Fiber.ofAxioms Γ).val :=
  (AxiomFamily.entails_iff_mem_sup Pure.inst.{u} S A Γ φ).mp (logic_sound A S Γ φ d)

/-- With deductively closed theorem sets as models, semantic closure of a raw
presentation is the existing deductive closure operator. -/
theorem semanticClosure_syntacticRooms :
    AxiomFamily.semanticClosure Derivation.syntacticRooms = Derivation.closure :=
  ClosureOperator.ext _ _ fun A => Subfunctor.ext (funext (Derivation.syntactic_fiber A))

/-- For standard Pure models, soundness gives the inclusion. -/
theorem deductiveClosure_le_semanticClosure (A : Axioms) :
    Derivation.closure A ≤ AxiomFamily.semanticClosure Pure.inst.{u} A :=
  fun S φ h => (AxiomFamily.entails_empty_iff Pure.inst.{u} S A φ).mp
    (logic_sound A S ∅ φ ((Derivation.mem_closure A S φ).mp h))

/-- Adding all deductive theorems as axioms gives an invertible institutional arrow. -/
theorem deductiveClosure_isIso (A : Axioms) :
    IsIso (family.{u}.map (homOfLE (Derivation.closure.le_closure A))) := by
  apply AxiomFamily.isIso_comorphism Pure.inst.{u}
  let c := AxiomFamily.semanticClosure Pure.inst.{u}
  exact le_antisymm (c.monotone (Derivation.closure.le_closure A))
    (c.closure_min (deductiveClosure_le_semanticClosure A) (c.isClosed_closure A))

namespace HOL

/-- The two formula trees are independent of the signature used to write them. -/
theorem judgmentTests_eq_sup (T : HolSig) :
    judgmentTests =
      instancesHom {(truthTest T).val} ⊔ instancesHom {(reflectionTest T).val} :=
  Subfunctor.ext <| funext fun S =>
    (congrArg₂ (· ∪ ·) (instancesHom_singleton_obj (truthTest S))
      (instancesHom_singleton_obj (reflectionTest S))).symm

theorem judgmentTests_le : judgmentTests ≤ axioms := by
  rintro S _ (rfl | rfl)
  · exact Rule.refl _ _
  · exact Rule.eqReflection _ _ _

theorem judgmentTests_obj_lt (S : HolSig) : judgmentTests.obj S < axioms.obj S :=
  lt_iff_le_not_ge.mpr ⟨judgmentTests_le S,
    Proofs.Logic.Isabelle.Institution.axioms_not_subset_tests S⟩

theorem judgmentTests_lt : judgmentTests < axioms :=
  lt_iff_le_not_ge.mpr ⟨judgmentTests_le,
    fun h => (judgmentTests_obj_lt ⟨HOLLight.initialSignature⟩).not_ge (h _)⟩

/-- Two instances admit exactly the models of the four schemas at every signature. -/
theorem judgmentTests_admitted (S : HolSig) :
    AxiomFamily.admitted Pure.inst.{u} S judgmentTests = AxiomFamily.admitted Pure.inst.{u} S axioms :=
  Set.Subset.antisymm (fun M h => (models_iff M.as).mpr (judge_eq_truth_of_tests M.as
    (h _ (.inl rfl)) (h _ (.inr rfl)))) (AxiomFamily.admitted_antitone Pure.inst.{u} S judgmentTests_le)

/-- Every presentation in the raw interval generates the same semantic theory. -/
theorem closure_eq_of_between {A : Axioms} (lo : judgmentTests ≤ A) (hi : A ≤ axioms) :
    AxiomFamily.semanticClosure Pure.inst.{u} A = AxiomFamily.semanticClosure Pure.inst.{u} axioms :=
  (AxiomFamily.semanticClosure_eq_iff Pure.inst.{u} A axioms).mpr fun S =>
    le_antisymm ((AxiomFamily.admitted_antitone Pure.inst.{u} S lo).trans (judgmentTests_admitted S).le)
      (AxiomFamily.admitted_antitone Pure.inst.{u} S hi)

theorem rooms_eq_of_between {A : Axioms} (lo : judgmentTests ≤ A) (hi : A ≤ axioms) :
    rooms.{u} A = rooms.{u} axioms :=
  AxiomFamily.institution_eq_of_semanticClosure_eq Pure.inst.{u} A axioms (closure_eq_of_between lo hi)

/-- The functor sends this strict syntactic inclusion to an isomorphism. -/
theorem judgmentTests_isIso : IsIso (family.{u}.map (homOfLE judgmentTests_le)) :=
  AxiomFamily.isIso_comorphism Pure.inst.{u} judgmentTests_le
    (closure_eq_of_between le_rfl judgmentTests_le)

/-- Adding further axioms to HOL retains exactly the ordinary truth judgments satisfying them. -/
theorem models_sup_iff (A : Axioms) {S : HolSig} (M : Pure.Model.{u} S) :
    Discrete.mk M ∈ AxiomFamily.admitted Pure.inst.{u} S (axioms ⊔ A) ↔
      M.judge = HOLLight.Carrier.Truth ∧ Discrete.mk M ∈ AxiomFamily.admitted Pure.inst.{u} S A := by
  rw [AxiomFamily.admitted_sup Pure.inst.{u} S axioms A]
  exact and_congr (models_iff M) Iff.rfl

end HOL
end Silmaril.Logic.Isabelle
