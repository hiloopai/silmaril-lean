module

public import Silmaril.Languages.Python.Compile.Closure.Link.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! Checked `co_freevars` of a retained direct ordinary class method. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.MethodFreevars

open Core.Closure
open Source (Scope ScopeTree Name Stmt)

/-- This producer is used only on a directly emitted module-class method
block. The generic function metadata scope/profile stays unchanged. -/
def directNames? (tree : ScopeTree) (block : Compile.Closure.Link.Block) : Option (List Name) := do
  let [ownerIndex, 0] := block.path | none
  let owner ← tree.atPath [ownerIndex]
  let scope ← tree.atPath block.path
  guard (tree.scope.context.kind == .module_ && owner.context.kind == .class_ &&
    owner.context.path == [ownerIndex] && scope.context.kind == .function && scope.context.path == block.path &&
    block.entry.layout == Compile.Closure.frameLayout scope && !(scope.context.read.contains "super") &&
    (scope.captures.isEmpty || scope.captures == [⟨"__class__", owner.context.path⟩]))
  return Compile.Closure.freeVarNames scope

def attach (tree : ScopeTree) (block : Compile.Closure.Link.Block) : Compile.Closure.Link.Block :=
  match directNames? tree block with
  | none => block
  | some names =>
    { block with entry := { block.entry with definition := { block.entry.definition with freevars := some names } } }

structure Test (scope : Scope) where
  receiver : Name
  reference : GlobalReference scope receiver
  member : Name
  needle : List UInt32
  positive : Bool

def polarity? : Source.Comparison → Option Bool
  | .in_ => some true
  | .notIn => some false
  | _ => none

inductive Translation (scope : Scope) : Stmt → Test scope → Prop where
  | checked {receiver member : Name} {needle : List UInt32} {op : Source.Comparison} {positive : Bool}
      (reference : GlobalReference scope receiver) (polarity : polarity? op = some positive) :
      Translation scope (.assert_ (.comparison (.text needle)
        [(op, .attribute (.attribute (.attribute (.name receiver) member) "__code__") "co_freevars")]) none)
        ⟨receiver, reference, member, needle, positive⟩

def check? (scope : Scope) : (source : Stmt) → Option {test // Translation scope source test}
  | .assert_ (.comparison (.text needle)
      [(op, .attribute (.attribute (.attribute (.name receiver) member) "__code__") "co_freevars")]) none => do
    guard (Class.ownedScalarName member)
    let reference ← globalReference? scope receiver
    match polarity : polarity? op with
    | none => none
    | some positive => some ⟨⟨receiver, reference, member, needle, positive⟩, .checked reference polarity⟩
  | _ => none

/-- Read the live own attribute of a stock, legacy-layout class. A plain
function in this position is unbound; no instance is supplied or created.
A represented scalar owns the attribute but cannot supply `__code__`. -/
def unbound (heap : Heap) (receiver : Value) (member : Name) : Except Failure Function := do
  let .linkedClass reference := receiver | throw .unsupportedClass
  let some cls := heap.liveClassDefinition reference | throw .unsupportedClass
  unless Class.ownedScalarName member && cls.base.isNone && cls.hierarchy.isNone && cls.metaclass.isNone &&
      cls.copiedNamespace.isNone && cls.prepareKeywords.isNone && cls.hooks.isEmpty do throw .unsupportedClass
  if let some value := Class.ownedField cls member then
    let some name := Class.valueTypeName heap (Value.ofTupleElement value) | throw .unsupportedClass
    throw (Class.missingAttribute name "__code__")
  else if let some (_, method) := cls.method.filter (·.1 == member) then
    return method
  else if cls.name.toUTF8.size ≤ 100 then
    throw (.defined (.raisedInstance (.message .attributeError
      (Core.Text.ofString s!"type object '{cls.name}' has no attribute '{member}'"))))
  else throw .unsupportedClass

inductive Error where
  | receiver (failure : Failure)
  | metadata (failure : Executor.MetadataFailure)
  | assertion

def inspect {scope : Scope} (table : Executor.CodeTable) (heap : Heap) (read : Name → Except Failure Value)
    (test : Test scope) : Except Error (Function × List Name) := do
  let method ← ((read test.receiver).bind fun value => unbound heap value test.member).mapError .receiver
  let names ← (Executor.readFreevars table (.function method)).mapError .metadata
  return (method, names)

def run {scope : Scope} (table : Executor.CodeTable) (heap : Heap) (read : Name → Except Failure Value)
    (test : Test scope) : Except Error Unit := do
  let (_, names) ← inspect table heap read test
  unless (names.any fun name => name.toList.map Char.val == test.needle) == test.positive do throw .assertion

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.MethodFreevars
