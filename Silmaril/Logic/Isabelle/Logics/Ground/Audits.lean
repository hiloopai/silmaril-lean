module

import Silmaril.Logic.Isabelle.Logics.Ground.Examples
import Silmaril.Logic.Isabelle.Logics.Ground.Translation.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics.Ground

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``rules_ne_bot, ``axioms_le, ``signature_valid, ``sentence_injective,
    ``realizes, ``map_derives, ``fromNative, ``modelExpansive, ``entails_iff,
    ``derives_iff_of_expansive, ``derives_set_iff, ``derives_iff, ``derives_empty_iff,
    ``mem_semanticClosure, ``reduct_expand, ``representative_unique, ``fragmentIso,
    ``derive_clause, ``nativeMap_id, ``nativeMap_comp, ``fromNative_deductive_natural, ``fromNative_natural, ``not_isIso_of_new_theorem,
    ``embedFragment_sen, ``embedFragment_mod, ``factorization, ``not_iso_full, ``fromNative_not_isIso,
    ``included_iff, ``semanticClosure_le_iff, ``semanticClosure_eq_iff, ``isIso_iff,
    ``concrete_iff, ``concreteIso, ``Examples.pure_two, ``Examples.semantic_not_one]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.Ground
