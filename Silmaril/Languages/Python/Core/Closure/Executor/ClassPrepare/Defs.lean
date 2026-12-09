module

public import Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector.Defs

/-! # Ordered empty-base class headers and retained `__prepare__`

This is a separate phase. It ends at the checked returned dictionary, before
class body execution or construction, and has no destination to publish. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Executor.ClassPrepare

open Core.Module.Dictionary (Entry Object)

structure Header (layout : Layout) where
  name : String
  keywords : List (String × PreparedArgument layout)

structure Binding where
  selected : LinkedClass
  hook : RetainedFunction
  /-- Original forwarded values, not the hook's fresh keyword dictionary. -/
  forwarded : List Entry

structure Invocation where
  binding : Binding
  className : String
  arguments : List Value

/-- Exactly the raw function was fetched from the live class. The selected
metaclass is not a hidden positional argument. -/
def Invocation.body (invocation : Invocation) (layout : Layout) : Body layout :=
  .returnCall (.literal (.function invocation.binding.hook.function)) (invocation.arguments.map .literal)

variable {layout : Layout}

def Header.valid (header : Header layout) : Bool :=
  let names := header.keywords.map Prod.fst
  names.contains "metaclass" && decide (names.Nodup) && names.length ≤ 8

def evalKeywordWith {H : Type} (ops : Preparation H) (globals : GlobalLookup) (frame : Frame layout)
    (entry : String × PreparedArgument layout) : EStateM Failure H (String × Value) := fun heap =>
  match entry.2.evalWith ops globals frame heap with
  | .ok value reached => .ok (entry.1, value) reached
  | .error failure reached => .error failure reached

/-- With no bases, CPython does not replace the explicit metaclass with a
base's metaclass. This rule only selects a live direct child of stock `type`
with its own retained ordinary prepare function. Stock fallback, legacy
single-method metadata and other descriptor/attribute routes are excluded. -/
def bindHeader (table : CodeTable) (heap : Heap) (reached : List (String × Value)) : Except Failure Binding := do
  let some (.linkedClass cls) := reached.lookup "metaclass" | throw .unsupportedClass
  unless Class.directTypeNewSubtype heap cls && cls.method.isNone do throw .unsupportedClass
  let [.prepare hook] := cls.hooks.filter (·.kind == .prepare) | throw .unsupportedClass
  let fn := hook.function
  let .ok row := Dispatch.resolve table fn.code | throw .unsupportedClass
  unless fn.code.layout.captures == 0 && hook.keywordFormals.length ≤ 2 &&
      row.parameters.slots.length == (if hook.keywordCollector.isSome then 3 else 2) do
    throw .unsupportedClass
  let forwarded := reached.filter (·.1 != "metaclass")
  if hook.keywordCollector.isNone && !forwarded.isEmpty then throw .unsupportedClass
  if let some (duplicate, _) := forwarded.find? (fun entry => hook.keywordFormals.contains entry.1) then
    throw (.defined (Class.typeError s!"{cls.name}.__prepare__() got multiple values for argument '{duplicate}'"))
  let some entries := KeywordCollector.entries? forwarded | throw .unsupportedClass
  return ⟨cls, hook, entries⟩

def buildInvocationWith {H : Type} (ops : Preparation H) (heap : H) (name : String) (binding : Binding) :
    EStateM.Result Failure H Invocation :=
  let positional := [Value.text (Core.Text.ofString name), .tuple []]
  if binding.hook.keywordCollector.isSome then
    let (object, after) := KeywordCollector.allocateWith ops heap binding.forwarded
    .ok ⟨binding, name, positional ++ [.dictionary object]⟩ after
  else .ok ⟨binding, name, positional⟩ heap

/-- A missing builder precedes header reads. Every keyword expression is
then evaluated once in source order, even if the reached metaclass or
keyword binding will fail. The hook collector is allocated only after
selection and binding checks, from a copy of the forwarded entries. -/
def Header.prepareWith {H : Type} (ops : Preparation H) (table : CodeTable) (globals : GlobalLookup)
    (builder : Class.Builder) (frame : Frame layout) (header : Header layout) : EStateM Failure H Invocation :=
  fun heap => match builder with
  | .missing => .error (.defined .missingBuildClass) heap
  | .stock =>
    if !header.valid then .error .unsupportedClass heap else
      match prepareArguments (evalKeywordWith ops globals frame) header.keywords heap with
      | .error failure reached => .error failure reached
      | .ok values reached =>
        match bindHeader table (ops.project reached) values with
        | .error failure => .error failure reached
        | .ok binding => buildInvocationWith ops reached header.name binding
  | .nonCallable | .unsupported => .error .unsupportedClass heap

/-- Do not normalize, copy, or allocate a replacement for the returned
namespace. Only supported exact dictionaries cross into the body phase.
For known nonmappings, preserve the stock `__build_class__` error. -/
def Invocation.checkedResult (invocation : Invocation) (heap : Heap) : Result → Except Failure Object
  | .error error => .error (.defined error)
  | .ok (.dictionary object) => do
    let some entries := heap.namespaceDictionaryEntries? object | throw .unsupportedClass
    unless Class.Prepared.validSpace entries do throw .unsupportedClass
    return object
  | .ok value@(.none) | .ok value@(.int _) | .ok value@(.bool _) | .ok value@(.float64 _) => do
    let name := invocation.binding.selected.name
    unless name.toUTF8.size < 200 do throw .unsupportedClass
    let some kind := Class.valueTypeName heap value | throw .unsupportedClass
    throw (.defined (Class.typeError s!"{name}.__prepare__() must return a mapping, not {kind}"))
  | .ok _ => .error .unsupportedClass

inductive Outcome where
  | failed (heap : Heap) (error : Failure)
  | pending (state : State)
  | reached (heap : Heap) (invocation : Invocation) (namespaceObject : Object)

def settle (invocation : Invocation) (result : List Event × State) : List Event × Outcome :=
  let (events, after) := result
  match after with
  | .finished reached result =>
    match invocation.checkedResult reached result with
    | .ok object => (events, .reached reached invocation object)
    | .error failure => (events, .failed reached failure)
  | other => (events, .pending other)

/-- Enter the ordinary executor with the actual selected function and
bounded binding, then stop after validating the result. A nonterminal
machine (including a profile fault) is exposed as such, never translated
into a Python exception or a fallback class construction. -/
def run (table : CodeTable) (globals : GlobalLookup) (builder : Class.Builder) (frame : Frame layout)
    (header : Header layout) (fuel : Nat) (heap : Heap) : List Event × Outcome :=
  match header.prepareWith Preparation.ordinary table globals builder frame heap with
  | .error failure reached => ([], .failed reached failure)
  | .ok invocation reached =>
    settle invocation (runPrefixWith table globals builder fuel (.running reached frame (invocation.body layout) []))

end Silmaril.Languages.Python.Core.Closure.Executor.ClassPrepare
