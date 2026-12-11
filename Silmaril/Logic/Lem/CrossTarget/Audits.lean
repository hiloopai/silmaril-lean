module

import Silmaril.Logic.Lem.CrossTarget.Examples
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.CrossTarget

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``Spine.checkSelections_ok, ``runs, ``linkSources_iff, ``compare_iff, ``compare_manual, ``checkAvailability_iff,
      ``inspectCoverage, ``inspectCoverage_iff, ``coverage_gap, ``inspection_strict, ``linkSources_inspected,
      ``prepared_same, ``linked_prepared_same, ``linked_types_eq,
      ``datatypePlan_eq, ``Linked.preparation, ``Linked.types_eq, ``Linked.typesEq?,
      ``Linked.inputs_eq, ``declarations_iff, ``Linked.inactive_iff,
      ``Linked.specAlias, ``Linked.jobAlias, ``Linked.publication, ``Audit.exclusive,
      ``Linked.representation, ``Audit.locked,
      ``classQualification_iff, ``numericQualification_iff, ``checkQualifications_iff,
      ``Linked.retained, ``Linked.sharedQualifications, ``finalFactories, ``Compared.value, ``Replay.denotes,
      ``Examples.hiddenInstance, ``Examples.retainedInstance,
      ``Linked.covered, ``Linked.aligned, ``groupedPair?, ``Linked.grouped, ``Linked.definitions,
      ``Linked.rechecked, ``otherPair?, ``fileSpecs_mem, ``OtherBody.next, ``OtherBody.stable,
      ``OtherBody.number, ``OtherBody.natPow, ``OtherBody.intPow, ``OtherBody.power?,
      ``installed_iff, ``resolves_iff, ``symbols_eq,
      ``Linked.publicKey, ``Linked.claimed, ``require_iff, ``declared_iff, ``Availability.swap,
      ``Availability.undefined, ``Availability.qualified, ``Linked.refuse, ``value_iff, ``family_iff,
      ``Shared.binding, ``Linked.shallow, ``Shared.family, ``eval_agree, ``saved_agree,
      ``run_agree, ``checked_agree, ``run_checked, ``Examples.checked,
      ``resolved_iff, ``AgreesOn.initial, ``AgreesOn.extend, ``Linked.agreement, ``Linked.agreement?,
      ``AgreesOn.run, ``Linked.claim_agrees, ``AgreesOn.value, ``AgreesOn.claim?, ``AgreesOn.value?,
      ``Linked.entails_on, ``Examples.chain,
      ``Linked.named, ``Linked.entails_agree, ``Examples.linked, ``Examples.flag, ``Examples.different, ``Examples.stable] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.CrossTarget
