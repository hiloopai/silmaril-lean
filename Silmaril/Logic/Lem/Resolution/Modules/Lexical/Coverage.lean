module

import Silmaril.Logic.Lem.Resolution.Modules.Lexical.Thms
import Silmaril.Logic.Lem.Directives.Process
meta import Lean.Util.CollectAxioms

/-! # Check the declaration inventory in the Lem coverage guide

The inventory is a check on raw syntax. The guide and the theorems
identify which further premises give a type, equation or interpretation.
-/

namespace Silmaril.Logic.Lem.Elaboration.Lexical
open Surface

run_elab do
  let rows := [
    (``DeclNode, [``DeclNode.types, ``DeclNode.value, ``DeclNode.spec, ``DeclNode.moduleDef, ``DeclNode.moduleAlias,
        ``DeclNode.modules, ``DeclNode.backendModules, ``DeclNode.relations, ``DeclNode.classDef, ``DeclNode.instanceDef,
        ``DeclNode.claim, ``DeclNode.directive]),
    (``ValueDef, [``ValueDef.plain, ``ValueDef.inline, ``ValueDef.transform, ``ValueDef.recursive]),
    (``Directive, [``Directive.compileMessage, ``Directive.renameModule, ``Directive.rename, ``Directive.asciiRep,
        ``Directive.termRep, ``Directive.typeRep, ``Directive.sorts, ``Directive.flag, ``Directive.termination,
        ``Directive.patternMatch]),
    (``TermRep, [``TermRep.undefined, ``TermRep.operator, ``TermRep.replacement, ``TermRep.special]),
    (``ModuleAction, [``ModuleAction.openOnly, ``ModuleAction.includeOnly, ``ModuleAction.importOnly,
        ``ModuleAction.openImport, ``ModuleAction.includeImport]),
    (``TypeBody, [``TypeBody.opaque, ``TypeBody.abbrev, ``TypeBody.record, ``TypeBody.variant]),
    (``ClaimKind, [``ClaimKind.lemma, ``ClaimKind.theorem, ``ClaimKind.assertion])]
  for (ty, forms) in rows do
    unless (← Lean.getConstInfoInduct ty).ctors == forms do
      throwError "Update the {ty} inventory and docs/projects/logic/lem-coverage.md"

-- These combinations are representable in the raw syntax. The pinned
-- checker rules them out, as do the indicated local judgments.
example {t s ts b u js} (restricted : ts ≠ .all) :
    ¬Action t s (.value (.transform ts b)) u js := by
  intro h; cases h with
  | install _ on => cases ts <;> first | exact restricted rfl | cases on
  | inactive _ res => cases res

example {env span v u} (ok : Directives.instanceMethod env span v = .ok u) :
    ∃ b, v = .plain .all b := by
  cases v with
  | plain ts b => cases ts <;> first | exact ⟨b, rfl⟩ | cases ok
  | _ => cases ok

run_elab do
  for thm in [``Namespace.lexical_contains_iff, ``Namespace.lexical_resolves_iff, ``Scope.install_lexical,
      ``ordinaryAt_of, ``Block.transport, ``Block.agree, ``Block.ordinary, ``OrdinaryAt.agree,
      ``Layout.has_trace, ``Layout.lexical, ``Trace.lexical, ``Projects.export_lookup, ``Projects.private_value,
      ``checkPrivate_sound, ``TypedFile.private_after, ``Projects.agree, ``TypedFile.lexical_agree, ``TypedFile.lexical_resolves_iff] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Elaboration.Lexical
