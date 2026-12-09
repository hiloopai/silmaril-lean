module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! Checked explicit class-cell capture in an ordinary one-method module class. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassCell

open Core.Closure
open Source (Scope Name Stmt)

abbrev layout : Layout := ⟨0, 1, 0⟩

structure SourcePlan where
  name : Name
  fields : Class.Assignments layout
  method : Name
  path : Source.BlockPath
  methodLayout : Layout
  captures : methodLayout.captures = 1
  formals : Parameters methodLayout
  body : Compile.Closure.Body.Code methodLayout

structure Build where
  name : Name
  fields : Class.Assignments layout
  method : Class.Method layout
  captures : method.ref.layout.captures = 1

/-- Use the ordinary class evaluator with a fresh empty owned cell. The
checked scalar suite cannot expose this cell or the class in progress.
Only a successful stock build fills the cell and returns a publishable
class. A failure exposes neither the staged cell nor the class. -/
def install (builder : Class.Builder) (globals : Executor.GlobalLookup) (heap : Heap) (source : Build) :
    EStateM.Result Failure Heap Value :=
  let (staged, frame) := Frame.fresh (layout := layout) heap Fin.elim0
  let plan : Class.Plan layout (Executor.Operand layout) :=
    ⟨source.name, [], source.fields, some (source.method, []), none, none, []⟩
  match Executor.evalClassWith .ordinary globals builder frame plan staged with
  | .error failure _ => .error failure heap
  | .ok cls reached =>
    match reached.write (frame.owned 0) cls with
    | some filled => .ok cls filled
    | none => .error .unsupportedClass heap

structure Site (scope : Scope) where
  callee : Name
  method : Name
  reference : GlobalReference scope callee

inductive Translation (scope : Scope) : Stmt → Site scope → Prop where
  | checked {callee method : Name} (reference : GlobalReference scope callee) :
    Translation scope (.expression (.callWith (.attribute (.callWith (.name callee) []) method) []))
      ⟨callee, method, reference⟩

def check? (scope : Scope) : (source : Stmt) → Option {site // Translation scope source site}
  | .expression (.callWith (.attribute (.callWith (.name callee) []) method) []) => do
    guard (!Class.reserved method)
    let reference ← globalReference? scope callee
    return ⟨⟨callee, method, reference⟩, .checked reference⟩
  | _ => none

/-- Only an exact default class with one lexical cell supports this
constructor lane. Selection of the called field still goes through the
normal attribute path on the actual returned instance. -/
def owner (heap : Heap) (value : Value) : Except Failure LinkedClass := do
  let .linkedClass descriptor := value | throw .unsupportedClass
  let some cls := heap.liveClassDefinition descriptor | throw .unsupportedClass
  unless cls.base.isNone && cls.hierarchy.isNone && cls.metaclass.isNone && cls.hooks.isEmpty &&
      cls.copiedNamespace.isNone && cls.prepareKeywords.isNone &&
      cls.attributes.all (fun (name, _) => !Class.reserved name || name == "__class__") do
    throw .unsupportedClass
  let some (name, method) := cls.method | throw .unsupportedClass
  if Class.reserved name then throw .unsupportedClass
  let [cell] := method.captures.toList | throw .unsupportedClass
  let some (some (.linkedClass lexical)) := heap.lookup cell | throw .unsupportedClass
  unless lexical.identity == cls.identity do throw .unsupportedClass
  return cls

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassCell
