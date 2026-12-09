module

public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter

open Standard Translated

/-- The record assembly binds the element fix separately from repair and insertion. -/
def setWith (fix : Object → Object → Object) (key value state : Object) : Object :=
  setRecord AppView.primitives key (AppView.elemDefault key.car) (fix key.car value) state

/-- Writer evaluation only reaches the inhibit case of the element dispatch.
This total extension leaves values at other field keys alone. -/
def selectedFix (field value : Object) : Object :=
  if field = BooleanReaders.inhibitInterruptsKey then boolFix value else value

def operations (fix : Object → Object → Object) : List (Name × AppView.Operation) :=
  [AppView.binary Source.writeName write,
   AppView.binary Source.writeAName write,
   (Source.xwName, ⟨4, fun args => setWith fix (.cons (args 0) (args 1)) (args 2) (args 3)⟩),
   (Source.setRecordName, ⟨3, fun args => setWith fix (args 0) (args 1) (args 2)⟩),
   AppView.binary Source.fixTopName (fun key value => fix key.car value),
   AppView.binary ⟨"X86ISA", "X86-ELEM-FIX"⟩ fix] ++ AppView.operations

def signature (fix : Object → Object → Object) : Signature := AppView.signatureOf (operations fix)

def eval (fix : Object → Object → Object) (scope : List Name) (body : Raw)
    (h : (lower (signature fix) scope body).isSome = true) (args : Fin scope.length → Object) : Object :=
  ((lower (signature fix) scope body).get h).eval (AppView.interpretationOf (operations fix)) args

end Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter
