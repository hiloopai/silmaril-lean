module

public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! # A checked identity list consumer

The target is private to one iteration of the comprehension. Its only use
is immediately after being bound, so appending the yielded value implements
that bind/read without publishing a name or copying the iterator.
-/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Executor.IdentityList

inductive Source where
  | named (name : String)
  | nullary (name : String)
  deriving DecidableEq, Repr

def Source.name : Source → String
  | .named name | .nullary name => name

structure Assertion where
  source : Source
  expected : List Core.Module.TupleDispatch.Element
  deriving DecidableEq, Repr

/-- A budget bounds protocol advances, including the final exhaustion check.
A cutoff is a model refusal, never a truncated list or a Python exception. -/
def pullFuel : Nat := 65

def fill {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (iterator : Value) (result : FlatList) : Nat → H → EStateM.Result Failure H Value
  | 0, heap => .error .unsupportedPreparedCall heap
  | fuel + 1, heap =>
    match advanceIteratorWith ops globals heap iterator table with
    | .error (.defined (.raisedInstance error)) reached =>
      if error.classify == .stopIteration then .ok (.flatList result) reached
      else .error (.defined (.raisedInstance error)) reached
    | .error error reached => .error error reached
    | .ok item reached =>
      match commitFlatListCall ops reached .append result item with
      | .error error reached => .error error reached
      | .ok _ reached => fill ops globals table iterator result fuel reached

/-- Acquire exactly once before allocating the list; resume and append in
alternation using the acquired cursor. Neither operation reads a builtin
name. -/
def collect {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (source : Value) (fuel : Nat) : EStateM Failure H Value := do
  let iterator ← fun heap => applyIteratorAction ops heap (Iterator.acquire (ops.project heap) source)
  let result ← fun heap => allocateFlatList ops heap []
  let .flatList object := result | throw .unsupportedPreparedCall
  fill ops globals table iterator object fuel

def applySource {H : Type} (ops : Preparation H) (heap : H) (source : Source) (value : Value) :
    EStateM.Result Failure H Value :=
  match source, value with
  | .named _, value => .ok value heap
  | .nullary _, .generatorFunction definition => createFunctionGenerator ops heap definition []
  | .nullary _, _ => .error .unsupportedPreparedCall heap

def prepareSource {H : Type} (ops : Preparation H) (globals : GlobalLookup) (source : Source) :
    EStateM Failure H Value := fun heap =>
  match (ops.project heap).lookupGlobal globals source.name with
  | none => .error (.defined (.nameError source.name)) heap
  | some value => applySource ops heap source value

/-- After the left list finishes, evaluate the right display and compare the
actual heap objects. On refusal the right display is not reached. -/
def check {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (expected : List Core.Module.TupleDispatch.Element) (source : Value) : EStateM Failure H Unit := do
  let left ← collect ops globals table source pullFuel
  let right ← fun heap => allocateFlatList ops heap expected
  let equal ← readHeap ops (fun heap => compareStockFlatEquality heap left right)
  unless equal do throw (.defined .assertionError)

/-- The named equality call has two positional arguments: a saved value and
one identity list display. Unlike `Assertion`, it must look up the helper
and the first argument before reaching the iterable. -/
structure EqualityCall where
  left : String
  iterable : String
  deriving DecidableEq, Repr

def EqualityCall.callee : String := "___assertEqual"

/-- The text collection profile permits up to 128 items and a final
exhaustion test. This does not change the budget of `Assertion`. -/
def EqualityCall.pullFuel : Nat := 129

def EqualityCall.prepare {H ε V : Type} (ops : Preparation H) (globals : GlobalLookup)
    (table : CodeTable) (read : String → EStateM ε H V) (asValue : V → Option Value)
    (fault : Failure → ε) (plan : EqualityCall) : EStateM ε H (V × V × Value) := do
  let callee ← read EqualityCall.callee
  let left ← read plan.left
  let saved ← read plan.iterable
  let some source := asValue saved | throw (fault .unsupportedPreparedCall)
  let right ← fun heap => match collect ops globals table source EqualityCall.pullFuel heap with
    | .ok value reached => .ok value reached
    | .error failure reached => .error (fault failure) reached
  return (callee, left, right)

/-- Invoke only the evidenced equality helper. Known noncallable stock
values fail *after* operand preparation; unknown overrides are not entered. -/
def EqualityCall.invoke (heap : Heap) (callee left right : Value) : Except Failure Value :=
  match callee with
  | .assertEqualHelper => NativeCallable.invokePure heap [left, right] .assertEqual
  | .none | .int _ | .bool _ | .float64 _ | .flatList _ | .text _ =>
    match Class.valueTypeName heap callee with
    | some name => .error (.defined (Class.typeError s!"'{name}' object is not callable"))
    | none => .error .unsupportedPreparedCall
  | _ => .error .unsupportedPreparedCall

end Silmaril.Languages.Python.Core.Closure.Executor.IdentityList
