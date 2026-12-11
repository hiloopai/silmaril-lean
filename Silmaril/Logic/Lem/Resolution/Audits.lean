module

import Silmaril.Logic.Lem.Resolution.Examples
import Silmaril.Logic.Lem.Resolution.Modules.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Elaboration

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Namespace.ContainsModule.moduleAt, ``Namespace.Resolves.resolve,
      ``Namespace.ContainsModule.unique, ``Namespace.Resolves.unique, ``Namespace.constructorAt_resolves,
      ``ModuleGroup.unique, ``Action.modules_unique, ``Action.alias_unique,
      ``moduleGroup_iff, ``ModuleGroup.checked, ``Action.modules_iff, ``Action.alias_iff,
      ``ModuleGroup.action_checked, ``ModuleGroup.missing, ``alias_checked, ``alias_missing, ``alias_duplicate,
      ``Scope.useModules_effects, ``Namespace.overlay_values, ``Namespace.overlay_modules, ``Namespace.overlay_types,
      ``Namespace.resolves_child_iff, ``Scope.enter_scope, ``Scope.putModule_tables, ``Scope.leave_scope,
      ``Scope.leave_resolves_iff, ``Layout.local_modules, ``Layout.child_identity, ``TypedFile.export_identity,
      ``traceLayout_child_error, ``TypedFile.requests_length, ``TypedFile.requests_empty_iff,
      ``mem_accessible_iff, ``publicNames_lookup, ``fileScope_lookup, ``Files.keep_interface,
      ``Files.keep_resolution, ``Build.append_value,
      ``Resolved.local_iff, ``Resolved.global_iff, ``Resolved.unique, ``Resolved.lowers_iff,
      ``Resolved.check_iff_unique, ``Resolved.check_iff_unique_lowering, ``Principal.resolved_instance_iff,
      ``Shallow.Value.find, ``Shallow.Value.unique, ``Shallow.Value.scheme_unique,
      ``Resolution.hidden_resolves, ``Resolution.hidden_lowers, ``Resolution.instances_differ,
      ``Resolution.hidden_rejected] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Elaboration
