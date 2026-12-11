module

import Silmaril.Logic.Isabelle.Derivation.Examples
import Silmaril.Logic.Isabelle.Derivation.Lattice.Examples
meta import Lean.Util.CollectAxioms

/-! Audit the Lean dependencies independently of the axioms of the object logics. -/

namespace Silmaril.Logic.Isabelle.Derivation

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``Pure.Derives.sound_at, ``Proof.nonempty_iff, ``Proof.bind_id, ``Proof.bind_bind,
    ``erase_proofs, ``map_judgments, ``Replacement.translation_comp, ``Replacement.lift_comp,
    ``proofFamily, ``erase_proofFamily, ``included_iff_axioms, ``included_iff_global, ``included_of_le,
    ``included_iff_replacement, ``included_iff_translation, ``included_iff_compatible,
    ``closure, ``included_iff_generated, ``generated_eq_iff, ``judgmentEmbedding_generated,
    ``val_sInf, ``sSup_eq_generated, ``generated_sSup, ``included_iff_fibers, ``Included.semantic_fiber,
    ``Included.models, ``Included.satisfaction, ``Included.restrict_forget, ``deductiveFamily_extends,
    ``Presented.Hom.logicMap, ``liftedFamily_obj_injective, ``liftedFamily_faithful,
    ``liftedFamily_proofs, ``liftedFamily_institutions, ``liftedFamily_logicMap, ``liftPadding_param,
    ``Examples.same_theory, ``Examples.not_raw, ``Examples.strict, ``Examples.distinct,
    ``Examples.liftedFamily_not_full, ``Examples.generated_meet_lt, ``Examples.reuse_ne_id,
    ``Examples.no_selfImp_lift, ``Examples.conditional_models, ``Examples.conditional_lt,
    ``Examples.conditional_incomplete]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Derivation
