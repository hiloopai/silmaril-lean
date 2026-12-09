module

public import Silmaril.Languages.Python.Core.Closure.Executor.ClassNew.Defs

/-! # Checked returned-object metaclass initialization

This phase takes a successful `__new__` return and the original class-call
operands. It does not publish a class or extend attribute mutation. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Executor.ClassInit

open Core.Module.Dictionary (Object)

inductive Completion where
  | initialized
  | skippedForeign
  deriving DecidableEq, Repr

structure Invocation where
  hook : RetainedFunction
  arguments : List Value

def Invocation.body (invocation : Invocation) (layout : Layout) : Body layout :=
  .returnCall (.literal (.function invocation.hook.function)) (invocation.arguments.map .literal)

/-- Special lookup starts at the returned object's actual metaclass, not
at the returned class's own namespace or at the global metaclass name.
Admit only the exact, still-live selected metaclass with its own ordinary
hook. Descriptor replacement, inheritance and stock fallback are refused. -/
def bind (table : CodeTable) (heap : Heap) (input : ClassNew.Input) (receiver : Value) :
    Except Failure (Option RetainedFunction) := do
  match ClassNew.initRoute input heap receiver with
  | .foreignScalar => return none
  | .unchecked => throw .unsupportedClass
  | .exactMetaclass =>
    let .linkedClass cls := receiver | throw .unsupportedClass
    let some identity := cls.metaclass | throw .unsupportedClass
    let actual ← Class.actualMetaclassAt heap cls identity
    unless actual.method.isNone do throw .unsupportedClass
    let [.initialize hook] := actual.hooks.filter (·.kind == .initialize) | throw .unsupportedClass
    input.checkBinding table heap hook s!"{actual.name}.__init__"
    return some hook

/-- Ordinary method binding supplies the exact returned class once. The
prepared dictionary is passed by identity and a collector, if declared,
is fresh and independent of both earlier collectors. -/
def prepareWith {H : Type} (ops : Preparation H) (table : CodeTable) (input : ClassNew.Input)
    (receiver : Value) : EStateM Failure H (Option Invocation) := fun heap =>
  match bind table (ops.project heap) input receiver with
  | .error failure => .error failure heap
  | .ok none => .ok none heap
  | .ok (some hook) =>
    let args := input.positional receiver
    if hook.keywordCollector.isSome then
      let object : Object := ⟨(ops.project heap).next⟩
      let after := ops.allocate heap (.dictionaryData input.forwarded)
      .ok (some ⟨hook, args ++ [.dictionary object]⟩) after
    else .ok (some ⟨hook, args⟩) heap

inductive Outcome where
  | failed (heap : Heap) (error : Failure)
  | pending (state : State)
  | completed (heap : Heap) (allocated : Value) (completion : Completion)

def checkReturn (heap : Heap) : Value → Except Failure Unit
  | .none => .ok ()
  | value => do
    let some name := Class.valueTypeName heap value | throw .unsupportedClass
    let name := String.fromUTF8Lossy (name.toUTF8.extract 0 200)
    throw (.defined (Class.typeError s!"__init__() should return None, not '{name}'"))

def settle (receiver : Value) (run : List Event × State) : List Event × Outcome :=
  let (events, state) := run
  match state with
  | .finished reached (.ok value) =>
    match checkReturn reached value with
    | .ok () => (events, .completed reached receiver .initialized)
    | .error failure => (events, .failed reached failure)
  | .finished reached (.error error) => (events, .failed reached (.defined error))
  | other => (events, .pending other)

/-- Run only after a successful allocation return. In particular a known
foreign scalar skips lookup/binding, but this boundary does not publish it.
Unsupported hook-body operations remain machine faults, not Python errors. -/
def run {layout : Layout} (table : CodeTable) (globals : GlobalLookup) (frame : Frame layout)
    (input : ClassNew.Input) (receiver : Value) (fuel : Nat) (heap : Heap) : List Event × Outcome :=
  match prepareWith Preparation.ordinary table input receiver heap with
  | .error failure reached => ([], .failed reached failure)
  | .ok none reached => ([], .completed reached receiver .skippedForeign)
  | .ok (some invocation) reached =>
    settle receiver (runPrefixWith table globals .stock fuel (.running reached frame (invocation.body layout) []))

end Silmaril.Languages.Python.Core.Closure.Executor.ClassInit
