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
  | .tuple _ | .tupleObject _ => .outsideProfile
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

end Silmaril.Languages.Python.Core.Closure.Exception
