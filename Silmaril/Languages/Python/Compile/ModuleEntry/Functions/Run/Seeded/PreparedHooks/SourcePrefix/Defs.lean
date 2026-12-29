module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Witness.Defs

/-! # Checked preceding class-body instructions

This bounded prefix grammar covers the class-body instruction preceding the
prepared statement in the pinned witness. Each successful service boundary
retains its complete effect and heap. It does not assert independent adequacy
of the class-body service or certify opaque source-scope analysis.
-/
@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.SourcePrefix
open Core.Module.SeededCall (Namespace)
open Core.Closure (Heap)
open Core.Closure.Executor.ClassStatement (Plan)

/-- Ordered, successful class-body prefixes. No whole-run equality is a rule. -/
inductive Steps {scope : Source.Scope} : Namespace → CallContext → List (Instruction scope) →
    Namespace → CallContext → List CallEvent → Prop where
  | nil (space : Namespace) (context : CallContext) : Steps space context [] space context []
  | classBody {space context body item heap binding rest finalSpace finalContext calls} :
      finishGlobalWrites space (observeClassBody space context body) = (item, heap) →
      item.binding = .ok binding →
      Steps (applyBinding (item.reachedNamespace space) binding) { context with heap } rest finalSpace finalContext calls →
      Steps space context (.classBody body :: rest) finalSpace finalContext (item.calls ++ calls)

/-- A computed prefix carries the full reached context, not just its heap. -/
structure Reached {scope : Source.Scope} (initialSpace : Namespace) (initialContext : CallContext)
    (instructions : List (Instruction scope)) where
  space : Namespace
  context : CallContext
  calls : List CallEvent
  steps : Steps initialSpace initialContext instructions space context calls

/-- Proof-producing check of the bounded prefix grammar. -/
def check? {scope : Source.Scope} (space : Namespace) (context : CallContext) :
    (instructions : List (Instruction scope)) → Option (Reached space context instructions)
  | [] => some ⟨space, context, [], .nil space context⟩
  | .classBody body :: rest =>
    match effect : finishGlobalWrites space (observeClassBody space context body) with
    | (item, heap) =>
      match accepted : item.binding with
      | .error _ => none
      | .ok binding =>
        match check? (applyBinding (item.reachedNamespace space) binding) { context with heap } rest with
        | none => none
        | some later => some ⟨later.space, later.context, item.calls ++ later.calls,
            .classBody effect accepted later.steps⟩
  | _ => none

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.SourcePrefix
