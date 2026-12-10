module

import Silmaril.Logic.Isabelle.Institution.Examples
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
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle
