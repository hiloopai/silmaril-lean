module

public import Silmaril.Languages.Python.Core.Closure.Executor.ClassPrepare.Defs

/-! # Checked metaclass allocation slot

Enter the retained static `__new__` after a successful empty-base class body.
This is a slot boundary, not a completed metaclass call. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Executor.ClassNew

open Core.Module.Dictionary (Entry Object)

structure Input where
  className : String
  selected : LinkedClass
  namespaceObject : Object
  forwarded : List Entry

/-- Pass only the original keyword sequence, never the prepare collector. -/
def Input.ofPrepared (invocation : ClassPrepare.Invocation) (object : Object) : Input :=
  ⟨invocation.className, invocation.binding.selected, object, invocation.binding.forwarded⟩

structure Invocation where
  wrapper : StaticNew
  arguments : List Value

def Invocation.body (invocation : Invocation) (layout : Layout) : Body layout :=
  .returnCall (.literal (.function invocation.wrapper.wrapped.function)) (invocation.arguments.map .literal)

/-- Both slots fill four fixed positional slots before handling the same
ordered keyword entries. Slot lookup itself is separate. -/
def Input.checkBinding (input : Input) (table : CodeTable) (heap : Heap)
    (hook : RetainedFunction) (qualified : String) : Except Failure Unit := do
  let fn := hook.function
  let .ok row := Dispatch.resolve table fn.code | throw .unsupportedClass
  unless fn.code.layout.captures == 0 && hook.keywordFormals.length ≤ 4 &&
      row.parameters.slots.length == (if hook.keywordCollector.isSome then 5 else 4) do
    throw .unsupportedClass
  let some entries := heap.namespaceDictionaryEntries? input.namespaceObject | throw .unsupportedClass
  unless Class.Prepared.validSpace entries do throw .unsupportedClass
  let names := input.forwarded.map Prod.fst
  unless names.all (fun | .text _ => true | _ => false) && decide (names.Nodup) &&
      !names.contains (Class.Prepared.key "metaclass") && names.length ≤ 7 do throw .unsupportedClass
  if hook.keywordCollector.isNone && !names.isEmpty then throw .unsupportedClass
  let duplicate := names.findSome? fun key => hook.keywordFormals.find? (fun name => Class.Prepared.key name == key)
  if let some duplicate := duplicate then
    throw (.defined (Class.typeError s!"{qualified}() got multiple values for argument '{duplicate}'"))

/-- Check the reached owner's own static wrapper, not the current global
binding of its name. Refuse changed/stale class metadata, scalar shadows,
other descriptors and inherited slot paths. -/
def Input.bind (input : Input) (table : CodeTable) (heap : Heap) : Except Failure StaticNew := do
  let cls := input.selected
  unless Class.directTypeNewSubtype heap cls && cls.method.isNone do throw .unsupportedClass
  let [.staticNew wrapper] := cls.hooks.filter (·.kind == .allocate) | throw .unsupportedClass
  unless wrapper.owner == cls.identity do throw .unsupportedClass
  input.checkBinding table heap wrapper.wrapped s!"{cls.name}.__new__"
  return wrapper

/-- The receiver is different at the two slots; the other positional
arguments are the original class-call operands. -/
def Input.positional (input : Input) (receiver : Value) : List Value :=
  [receiver, .text (Core.Text.ofString input.className), .tuple [], .dictionary input.namespaceObject]

/-- The static descriptor supplies no implicit receiver. The stock slot
prepends the selected metaclass exactly once; the ordinary call machine
binds these positional values and the fresh collector. -/
def Input.prepareWith {H : Type} (ops : Preparation H) (table : CodeTable) (input : Input) :
    EStateM Failure H Invocation := fun heap =>
  match input.bind table (ops.project heap) with
  | .error failure => .error failure heap
  | .ok wrapper =>
    let args := input.positional (.linkedClass input.selected)
    if wrapper.wrapped.keywordCollector.isSome then
      let object : Object := ⟨(ops.project heap).next⟩
      let after := ops.allocate heap (.dictionaryData input.forwarded)
      .ok ⟨wrapper, args ++ [.dictionary object]⟩ after
    else .ok ⟨wrapper, args⟩ heap

inductive InitRoute where
  /-- The result is a live class with the exact selected metaclass. No init has run. -/
  | exactMetaclass
  /-- A known stock scalar cannot be an instance of this metaclass. -/
  | foreignScalar
  /-- Preserve the return, but make no claim about subsequent routing. -/
  | unchecked
  deriving DecidableEq, Repr

def initRoute (input : Input) (heap : Heap) : Value → InitRoute
  | .linkedClass cls =>
    if Class.Heap.liveClass heap cls && cls.metaclass == some input.selected.identity &&
        Class.directTypeNewSubtype heap input.selected then .exactMetaclass
    else .unchecked
  | value => if value.tupleElement?.isSome then .foreignScalar else .unchecked

inductive Outcome where
  | failed (heap : Heap) (error : Failure)
  | pending (state : State)
  | returned (heap : Heap) (value : Value) (route : InitRoute)

def settle (input : Input) (run : List Event × State) : List Event × Outcome :=
  let (events, state) := run
  match state with
  | .finished reached (.ok value) => (events, .returned reached value (initRoute input reached value))
  | .finished reached (.error error) => (events, .failed reached (.defined error))
  | other => (events, .pending other)

/-- Run the custom allocation hook and stop at its return. Neither init nor
class-statement publication can be performed by this entry point. -/
def run {layout : Layout} (table : CodeTable) (globals : GlobalLookup) (frame : Frame layout)
    (input : Input) (fuel : Nat) (heap : Heap) : List Event × Outcome :=
  match input.prepareWith Preparation.ordinary table heap with
  | .error failure reached => ([], .failed reached failure)
  | .ok invocation reached =>
    settle input (runPrefixWith table globals .stock fuel (.running reached frame (invocation.body layout) []))

end Silmaril.Languages.Python.Core.Closure.Executor.ClassNew
