module

public import Silmaril.Languages.Python.Core.Closure.Defs

/-! # Live stock exception filters -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Exception

inductive HandlerClass where
  | stock (kind : ExceptionClass)
  | invalid
  | outsideProfile

def handlerClass : Value → HandlerClass
  | .exceptionClass kind => .stock kind
  | .tuple _ | .functionTuple .. | .tupleObject _ => .outsideProfile
  | _ => .invalid

def HandlerClass.checked : HandlerClass → Except (Option RuntimeError) ExceptionClass
  | .stock kind => .ok kind
  | .invalid => .error (some .invalidHandlerClass)
  | .outsideProfile => .error none

def matchClass {Value : Type} (lookup : String → Option Value) (classOf : Value → HandlerClass)
    (actual : ExceptionClass) (name : String) : Except (Option RuntimeError) Bool :=
  match lookup name with
  | none => .error (some (.nameError name))
  | some value => (classOf value).checked.map fun expected => decide (expected.catches actual)

def contextAttribute : String := "__context__"

/-- Materialize a fresh exhaustion exception at the reached heap frontier.
The caller must have witnessed the stock call in an inactive context. -/
def unchainedStopIteration (heap : Heap) : RuntimeError × Heap :=
  let instanceValue := ExceptionInstance.unchainedStopIteration ⟨heap.next⟩
  (.raisedInstance instanceValue, (heap.allocate (.exceptionInstance instanceValue)).2)

/-- Payload-only exceptions leave context untracked. Only a live witness of
absence supplies the Python singleton. -/
def readContext (heap : Heap) : Value → Except Failure Value
  | .exceptionInstance (.unchainedStopIteration identity) =>
    match heap.lookup identity with
    | some (some (.exceptionInstance (.unchainedStopIteration stored))) =>
      if stored = identity then .ok .none else .error .unsupportedExceptionContext
    | _ => .error .unsupportedExceptionContext
  | _ => .error .unsupportedExceptionContext

end Silmaril.Languages.Python.Core.Closure.Exception
