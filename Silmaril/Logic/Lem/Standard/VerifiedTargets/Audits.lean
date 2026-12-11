module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Examples.Thms
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions.Thms
meta import Lean.Util.CollectAxioms

/-! # Axiom dependencies of the linked targets and both source replays -/

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``keep_injective, ``represents, ``residual_eval, ``unfold_eval,
      ``holds_iff, ``holds_of_covers, ``restore_reduct, ``reduct_injOn, ``restore_free,
      ``expands_iff, ``canExtend_iff_inputs, ``entails_of_inputs, ``named_valid_iff,
      ``instance_sound, ``termJob_iff, ``termKey_iff, ``retainSites_iff, ``classify,
      ``definition_job, ``selected_eval, ``selected_holds_iff, ``sorted_iff, ``slot_iff, ``hol4_slot_iff,
      ``isabelle_iff, ``isabelle_law, ``isabelle_expansion, ``isabelle_observations,
      ``isabelle_borrow, ``isabelle_named, ``hol4_iff, ``hol4_value, ``hol4_law,
      ``hol4_expansion, ``hol4_observations, ``hol4_borrow, ``hol4_named,
      ``Examples.linked, ``Examples.consistent, ``Examples.installed, ``Examples.sites, ``Examples.canonical,
      ``Examples.cons_value, ``Examples.retained, ``Examples.uses_initial, ``Examples.uses_installed,
      ``Examples.hol4_prepend, ``Examples.compatible_iff, ``Examples.cons_expansion,
      ``Examples.isabelle_prepend, ``Examples.representsCons, ``Examples.dropped_head,
      ``Examples.isabelle_outcome, ``Examples.hol4_outcome,
      ``retain_after, ``import_value, ``hol4_import_iff, ``hol4_after_iff,
      ``Examples.after, ``Examples.push_key, ``Examples.display_name, ``Examples.instances,
      ``Examples.messages, ``Examples.push_check,
      ``Fractions.canonical, ``Fractions.selected, ``Fractions.retained, ``Fractions.call_iff,
      ``Fractions.function_iff, ``Fractions.pinned_iff, ``Fractions.isabelle_function,
      ``Fractions.slot_value, ``Fractions.compatible_iff, ``Fractions.hol4_fraction, ``Fractions.zero_model] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets
