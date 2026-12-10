module

import Silmaril.Logic.Isabelle.Institution.AxiomLattice.Examples
meta import Lean.Util.CollectAxioms

/-! Check the transitive Lean axioms of the principal constructions and results.
The object axioms in each presentation are separate from Lean's axiom policy. -/

namespace Silmaril.Logic.Isabelle

open Institution

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``AxiomFamily.family, ``AxiomFamily.emptyIso, ``AxiomFamily.restrict_forget,
    ``AxiomFamily.restrict_comp, ``AxiomFamily.satisfaction, ``AxiomFamily.entails_iff,
    ``Pure.inst, ``Pure.Derives.sound, ``family, ``pureInitial, ``pureInitialUnder,
    ``pure_not_initial, ``logic_sound, ``inclusion_toInstCoHom, ``HOL.models_iff, ``HOL.fromHOL,
    ``HOL.entails_iff, ``HOL.derivable_sound, ``Examples.objectIdentity, ``Examples.boolSubst,
    ``Examples.specializeRefl,
    ``Examples.hol_derives_truth, ``Examples.pure_not_derives_truth, ``Examples.hol_not_derives_falsity]
  let lattice := [``AxiomFamily.declarations, ``AxiomFamily.generatedTheory, ``AxiomFamily.atSignature_eq,
    ``AxiomFamily.admissions, ``AxiomFamily.modelEquiv_restrict, ``AxiomFamily.modelExpansive_iff,
    ``AxiomFamily.admitted_iSup, ``AxiomFamily.admitted_iInf_of_closed,
    ``AxiomFamily.generatedTheory_iInf_of_closed, ``AxiomFamily.generatedTheory_le_iff_entails,
    ``AxiomFamily.consequences_le_iff, ``AxiomFamily.roomSys_map_component,
    ``AxiomFamily.conservative_iff_modelExpansive,
    ``AxiomFamily.semanticClosure_eq_iff, ``AxiomFamily.closed_iInf, ``AxiomFamily.closed_iSup,
    ``AxiomFamily.familyClosureIso, ``AxiomFamily.familyClosureIso_hom_app,
    ``semanticClosure_syntacticRooms, ``deductiveClosure_le_semanticClosure, ``deductiveClosure_isIso,
    ``instancesHom, ``derives_mem_sup, ``HOL.judgmentTests_lt, ``HOL.rooms_eq_of_between,
    ``HOL.judgmentTests_isIso, ``HOL.models_sup_iff, ``Examples.standard_tests,
    ``Examples.both_mem_join, ``Examples.both_not_mem_union, ``Examples.testsAsOne_admitted,
    ``Examples.admitted_inf_strict, ``Examples.generatedTheory_inf_strict]
  let comparison := [``AxiomFamily.isIso_comorphism_iff,
    ``semanticClosure_deductiveClosure, ``deductiveClosure_semanticClosure,
    ``SemanticTheory.gi, ``SemanticTheory.toDeductive_ofDeductive_eq_iff,
    ``SemanticTheory.ofDeductive_iSup, ``SemanticTheory.toDeductive_iInf,
    ``SemanticTheory.generation_eq, ``SemanticTheory.closedFamilyIso, ``deductiveGenerationIso,
    ``deductiveFamilyIso, ``deductiveFamilyIso_hom_app, ``deductiveFamily_map_isIso_iff,
    ``Examples.conditional_lt_deductive, ``Examples.conditional_lt_semantic,
    ``Examples.ofDeductive_not_injective, ``Examples.conditional_isIso,
    ``Examples.padded_semantic_lt, ``Examples.padded_not_isIso]
  for name in checked ++ lattice ++ comparison do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle
