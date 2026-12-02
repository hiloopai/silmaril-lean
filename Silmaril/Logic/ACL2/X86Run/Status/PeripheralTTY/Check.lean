module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Source
public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY

open Standard Translated

def selectedFix (key value : Object) : Object :=
  if key = inputKey ∨ key = outputKey then bufferFix value else value

def operations : List (Name × AppView.Operation) :=
  [AppView.unary Source.inputName input,
   AppView.unary Source.inputAName input,
   AppView.unary Source.outputName output,
   AppView.unary Source.outputAName output,
   AppView.binary Source.setInputName (setBuffer inputKey),
   AppView.binary Source.setInputAName (setBuffer inputKey),
   AppView.binary Source.setOutputName (setBuffer outputKey),
   AppView.binary Source.setOutputAName (setBuffer outputKey),
   AppView.unary Source.bufferFixName bufferFix,
   AppView.binary ⟨"COMMON-LISP", "CONS"⟩ Object.cons] ++
    InhibitWriter.operations selectedFix

def eval (scope : List Name) (body : Raw)
    (h : (lower (AppView.signatureOf operations) scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower (AppView.signatureOf operations) scope body).get h).eval
    (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY
