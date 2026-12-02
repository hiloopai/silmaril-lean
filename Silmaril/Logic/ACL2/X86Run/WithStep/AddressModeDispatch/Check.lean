module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch

open Standard Object Translated Status

def operations : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"COMMON-LISP", "EQL"⟩ Object.eql,
   AppView.binary ⟨"COMMON-LISP", "="⟩ Object.equal,
   AppView.binary ⟨"COMMON-LISP", "<"⟩ Object.less,
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ Object.logicalNot,
   AppView.binary ⟨"X86ISA", "SEG-VISIBLEI"⟩ visible,
   AppView.binary ⟨"X86ISA", "SEG-VISIBLEI$A"⟩ visible,
   (AppView.Source.xrName, ⟨3, fun args => persistentRead (args 0) (args 1) (args 2)⟩)]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch
