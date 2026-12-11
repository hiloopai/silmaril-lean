module

public import Silmaril.Logic.Isabelle.Institution.AxiomLattice.Thms
public import Silmaril.Logic.Isabelle.Derivation.Lattice.Examples
public import Silmaril.Logic.Isabelle.Derivation.Examples

@[expose] public section

/-! # Two independent HOL axioms and a disjoint equivalent presentation -/

namespace Silmaril.Logic.Isabelle.Examples

open CategoryTheory Institution Institution.AxiomFamily HOLLight
open Institution.Metatheory (HolSig)

universe u

def reflectionOnly : Axioms := instancesHom {(HOL.reflectionTest initial).val}

theorem split_tests : truthOnly ⊔ reflectionOnly = HOL.judgmentTests :=
  (HOL.judgmentTests_eq_sup initial).symm

/-- Encode the conjunction of the two closed tests as `(T ⟹ R ⟹ p) ⟹ p`.
Pure validity quantifies over the fresh proposition parameter `p`. -/
def bothTests (S : HolSig) : Pure.Sentence S :=
  ⟨.imp (.imp (HOL.truthTest S).val (.imp (HOL.reflectionTest S).val (.param 0))) (.param 0),
    ⟨(HOL.truthTest S).property, (HOL.reflectionTest S).property, trivial⟩, trivial⟩

def testsAsOne : Axioms := instancesHom {(bothTests initial).val}

theorem derives_both (S : HolSig) :
    (logic.{u} HOL.judgmentTests).Derives S ∅ (bothTests S) :=
  .impI (bothTests S).property.1 (.impE (.impE (.hyp (bothTests S).property.1 (.head _))
    (.reuse (.extra (HOL.truthTest S) (.inl (.inl rfl)))))
    (.reuse (.extra (HOL.reflectionTest S) (.inl (.inr rfl)))))

/-- At each valuation instantiate the fresh parameter by each conjunct in turn. -/
theorem valid_both_iff {S : HolSig} (M : Pure.Model.{u} S) :
    Pure.Valid M (bothTests S) ↔ Pure.Valid M (HOL.truthTest S) ∧ Pure.Valid M (HOL.reflectionTest S) :=
  ⟨fun h =>
    ⟨fun ρ ν π => h ρ ν (fun _ => Pure.Holds M ρ ν π BoundEnv.empty (HOL.truthTest S).val) (fun t _ => t),
     fun ρ ν π => h ρ ν (fun _ => Pure.Holds M ρ ν π BoundEnv.empty (HOL.reflectionTest S).val) (fun _ r => r)⟩,
   fun h ρ ν π k => k (h.1 ρ ν π) (h.2 ρ ν π)⟩

theorem testsAsOne_admitted (S : HolSig) :
    admitted Pure.inst.{u} S testsAsOne = admitted Pure.inst.{u} S HOL.judgmentTests :=
  Set.ext fun M => (admitted_singleton_iff M.as (bothTests S)).trans <|
    (valid_both_iff M.as).trans
      ⟨fun h _ e => e.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2),
       fun h => ⟨h _ (.inl rfl), h _ (.inr rfl)⟩⟩

theorem testsAsOne_inf : HOL.judgmentTests ⊓ testsAsOne = ⊥ := by
  apply bot_unique
  rintro S φ ⟨rfl | rfl, e⟩ <;> cases e

abbrev accepting := Derivation.Examples.accepting.{0}

theorem accepting_truthOnly : Discrete.mk accepting ∈ admitted Pure.inst initial truthOnly :=
  Derivation.Examples.accepts_truth

theorem rejecting_reflectionOnly :
    Discrete.mk rejecting ∈ admitted Pure.inst initial reflectionOnly :=
  (admitted_singleton_iff rejecting (HOL.reflectionTest initial)).mpr
    fun _ _ _ h => h.choose_spec.2.elim

/-- The join still has the ordinary standard model. -/
theorem standard_tests :
    Discrete.mk (HOL.expand (S := initial) Model.standard.{u}) ∈
      admitted Pure.inst.{u} initial HOL.judgmentTests :=
  admitted_antitone Pure.inst.{u} initial HOL.judgmentTests_le (HOL.expand_models _)

theorem rejecting_not_both : ¬ Pure.Valid rejecting (bothTests initial) :=
  fun h => rejects_truth ((valid_both_iff rejecting).mp h).1

theorem accepting_not_both : ¬ Pure.Valid accepting (bothTests initial) := by
  intro h
  obtain ⟨ht, hr⟩ := (valid_both_iff accepting).mp h
  exact Carrier.not_truth_falsity ((HOL.judge_eq_truth_of_tests accepting ht hr) ▸
    (show accepting.judge Carrier.falsity from trivial))

theorem both_mem_join :
    bothTests initial ∈
      (generatedTheory Pure.inst.{u} initial (truthOnly ⊔ reflectionOnly : Axioms)).val := by
  rw [split_tests]
  exact (entails_empty_iff Pure.inst.{u} initial _ _).mp
    (logic_sound HOL.judgmentTests initial ∅ _ (derives_both initial))

theorem both_not_mem_union :
    bothTests initial ∉ (generatedTheory Pure.inst.{0} initial truthOnly).val ∪
      (generatedTheory Pure.inst.{0} initial reflectionOnly).val :=
  fun h => h.elim (fun t => accepting_not_both (t _ accepting_truthOnly))
    (fun r => rejecting_not_both (r _ rejecting_reflectionOnly))

/-- A raw meet can admit strictly more models than the union of the two model classes. -/
theorem admitted_inf_strict :
    admitted Pure.inst.{0} initial HOL.judgmentTests ∪ admitted Pure.inst.{0} initial testsAsOne <
      admitted Pure.inst.{0} initial (HOL.judgmentTests ⊓ testsAsOne) := by
  rw [testsAsOne_inf, admitted_bot, testsAsOne_admitted, Set.union_self]
  exact lt_iff_le_not_ge.mpr ⟨Set.subset_univ _, fun h =>
    rejects_truth (h (Set.mem_univ (Discrete.mk rejecting)) _ (.inl rfl))⟩

/-- Taking the meet before closure can lose a common consequence. -/
theorem generatedTheory_inf_strict :
    generatedTheory Pure.inst.{0} initial (HOL.judgmentTests ⊓ testsAsOne) <
      generatedTheory Pure.inst.{0} initial HOL.judgmentTests ⊓
        generatedTheory Pure.inst.{0} initial testsAsOne := by
  rw [(generatedTheory_eq_iff _ _ _ _).mpr (testsAsOne_admitted initial), inf_idem,
    lt_iff_le_not_ge, generatedTheory_le_iff, generatedTheory_le_iff]
  simpa only [testsAsOne_admitted, Set.union_self, lt_iff_le_not_ge] using admitted_inf_strict

/-! ## Comparing the deductive and standard semantic theories -/

open Derivation.Examples (conditionalTruth conditional_included conditional_lt conditional_models)

/-- The two strictly ordered deductive theories have the same image. -/
theorem conditional_identified :
    SemanticTheory.ofDeductive.{u} (Derivation.generated conditionalTruth) =
      SemanticTheory.ofDeductive.{u} (Derivation.generated truthOnly) := by
  rw [SemanticTheory.ofDeductive_generated, SemanticTheory.ofDeductive_generated]
  exact Subtype.ext ((semanticClosure_eq_iff Pure.inst.{u} _ _).mpr conditional_models)

theorem ofDeductive_not_injective : ¬ Function.Injective SemanticTheory.ofDeductive.{u} :=
  fun h => conditional_lt.ne (h conditional_identified)

/-- Pure reflexivity is a theorem absent from the conditional presentation. -/
theorem conditional_lt_deductive : conditionalTruth < Derivation.closure conditionalTruth := by
  let r : Pure.Sentence initial := ⟨.eq .bool Tm.truth Tm.truth, HasType.truth, HasType.truth⟩
  exact lt_iff_le_not_ge.mpr ⟨Derivation.closure.le_closure _, fun h =>
    Pure.Formula.noConfusion (h initial ((Derivation.mem_closure _ _ r).mpr (.refl HasType.truth)))⟩

/-- Truth itself is a semantic consequence absent from the deductive closure. -/
theorem conditional_lt_semantic :
    Derivation.closure conditionalTruth < semanticClosure Pure.inst.{u} conditionalTruth := by
  rw [(semanticClosure_eq_iff Pure.inst.{u} conditionalTruth truthOnly).mpr conditional_models]
  exact lt_of_lt_of_le conditional_lt (deductiveClosure_le_semanticClosure truthOnly)

/-- Strict deductive inclusion becomes an invertible institution comorphism. -/
theorem conditional_isIso :
    IsIso (Derivation.deductiveFamily.{u}.map
      (homOfLE (show Derivation.Deductive.mk conditionalTruth ≤ ⟨truthOnly⟩ from conditional_included))) :=
  (deductiveFamily_map_isIso_iff _).mpr conditional_identified

/-- The mixed consequence of the two tests separates truth alone from HOL. -/
theorem truthOnly_semantic_lt :
    semanticClosure Pure.inst.{0} truthOnly < semanticClosure Pure.inst.{0} HOL.axioms :=
  lt_iff_le_not_ge.mpr ⟨(semanticClosure Pure.inst).monotone truthOnly_le, fun h =>
    both_not_mem_union (.inl (h initial ((semanticClosure Pure.inst).monotone
      (split_tests.le.trans HOL.judgmentTests_le) initial both_mem_join)))⟩

theorem padded_semantic_lt :
    SemanticTheory.ofDeductive.{0} (Derivation.generated Derivation.Examples.paddedTruth) <
      SemanticTheory.ofDeductive.{0} (Derivation.generated HOL.axioms) := by
  rw [Derivation.Examples.same_theory, SemanticTheory.ofDeductive_generated,
    SemanticTheory.ofDeductive_generated]
  exact truthOnly_semantic_lt

/-- The strict inclusion from padded truth into HOL remains noninvertible. -/
theorem padded_not_isIso :
    ¬ IsIso (Derivation.deductiveFamily.{0}.map
      (homOfLE (show Derivation.Deductive.mk Derivation.Examples.paddedTruth ≤ ⟨HOL.axioms⟩ from
        Derivation.included_iff_generated.mpr Derivation.Examples.strict.le))) :=
  fun h => padded_semantic_lt.ne ((deductiveFamily_map_isIso_iff _).mp h)

end Silmaril.Logic.Isabelle.Examples
