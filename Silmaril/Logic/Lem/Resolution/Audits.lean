module

import Silmaril.Logic.Lem.Resolution.Examples
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Elaboration

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Namespace.ContainsModule.moduleAt, ``Namespace.Resolves.resolve,
      ``Namespace.ContainsModule.unique, ``Namespace.Resolves.unique, ``Namespace.constructorAt_resolves,
      ``ModuleGroup.unique, ``Action.modules_unique, ``Action.alias_unique,
      ``Resolved.local_iff, ``Resolved.global_iff, ``Resolved.unique, ``Resolved.lowers_iff,
      ``Resolved.check_iff_unique, ``Resolved.check_iff_unique_lowering, ``Principal.resolved_instance_iff,
      ``Shallow.Value.find, ``Shallow.Value.unique, ``Shallow.Value.scheme_unique,
      ``Resolution.hidden_resolves, ``Resolution.hidden_lowers, ``Resolution.instances_differ,
      ``Resolution.hidden_rejected] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Elaboration
