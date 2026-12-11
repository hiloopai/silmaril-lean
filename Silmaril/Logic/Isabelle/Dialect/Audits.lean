module

import Silmaril.Logic.Isabelle.Dialect.Examples
import Silmaril.Logic.Isabelle.Dialect.HOL
import Silmaril.Logic.Isabelle.Dialect.ILL
meta import Lean.Util.CollectAxioms

/-! Transitive Lean axiom audit of the two constructions and their comparisons. -/

namespace Silmaril.Logic.Isabelle.Dialect

open Institution Institution.AxiomFamily

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let indexed := [``IndexedLogic.flat, ``IndexedLogic.flat_map, ``IndexedLogic.piFamily,
    ``IndexedLogic.comparisons, ``IndexedLogic.sound_iff, ``IndexedLogic.complete_iff,
    ``IndexedLogic.restrict_rooms, ``IndexedLogic.restrict_deduction, ``IndexedLogic.ι_conservative,
    ``IndexedLogic.pre_comp, ``IndexedLogic.pre_conservative, ``IndexedLogic.pre_modelExpansive]
  let labelled := [``AxiomFamily.flat_eq, ``Labelled.rooms, ``Labelled.reduct_underlying,
    ``Labelled.label_eq_of_hom, ``Labelled.label_reduct, ``Labelled.tag_reduct, ``Labelled.tagFullyFaithful,
    ``Labelled.range_tag, ``Labelled.sat_tag, ``Labelled.ordinary_invariant, ``Labelled.sat_declared,
    ``Labelled.map_declared, ``Labelled.fromBase_modelExpansive, ``Labelled.ordinary_iff,
    ``Labelled.requirement_iff, ``Labelled.fromTotal, ``Labelled.fromTotal_modelExpansive,
    ``Labelled.retag_untag, ``Labelled.queries_iff, ``Labelled.entails_iff, ``Labelled.entails_query_iff,
    ``Labelled.toFibre_ofFibre, ``Labelled.ofFibre_toFibre]
  let dialect := [``raw_institutions, ``deductive_institutions, ``translated_institutions, ``raw_piFamily,
    ``graph_institutions, ``toIncluded, ``toTranslated, ``hom_iff, ``deductive_hom_iff, ``extend_comp,
    ``extend_forget, ``Dialect.satisfaction, ``fixed_rooms, ``fixed_deduction, ``deductive_sound,
    ``translated_sound, ``sound, ``comparison, ``encode_modelExpansive, ``proof_iff, ``proof_theorems,
    ``mapProof_id, ``mapProof_comp, ``mapProof_family, ``proof_of_included, ``assuming_of_included,
    ``ordinary_iff, ``assuming_iff, ``assuming_sound, ``model_theorems, ``viaDialect_modelExpansive,
    ``hol_iff, ``ground_proof_iff, ``ground_model_iff, ``groundChange_sen]
  let hol := [``HOL.fromNative_eq, ``HOL.fixed_reduct, ``HOL.fixed_sentence,
    ``HOL.fromNative_modelExpansive, ``HOL.viaDialect_eq, ``HOL.map_sentence, ``HOL.map_reduct,
    ``HOL.labelledIso, ``HOL.labelledIso_sen, ``HOL.labelledIso_mod, ``HOL.labelledIso_expand,
    ``HOL.required_reduct_not_injective]
  let examples := [``Examples.pure_to_hol, ``Examples.hol_strict, ``Examples.hol_required,
    ``Examples.truth_not_unconditional, ``Examples.same_ordinary, ``Examples.different_declarations,
    ``Examples.derived_not_declared, ``Examples.semantic_not_provable, ``Examples.incomplete,
    ``Examples.ifol_to_zf, ``ILL.inclusion, ``ILL.proof_mono, ``ILL.entails_mono,
    ``ILL.proof_separation, ``ILL.proof_not_conservative, ``ILL.resource_rejects,
    ``ILL.model_separation, ``ILL.semantic_not_conservative, ``ILL.literal_inhabited,
    ``ILL.resource_outside_range, ``ILL.not_modelExpansive, ``ILL.requirement_separation]
  for name in indexed ++ labelled ++ dialect ++ hol ++ examples do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Dialect
