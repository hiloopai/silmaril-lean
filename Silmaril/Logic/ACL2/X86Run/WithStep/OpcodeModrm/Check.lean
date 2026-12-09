module

public import Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm

open Standard Translated Status

def atom (x : Object) : Object := .ofBool (!x.consp)

def operations : List (Name × AppView.Operation) :=
  [AppView.unary Source.mode64Name mode64,
   AppView.unary Source.mode32Name mode32,
   (Source.aref1Name, ⟨3, fun args => aref1 (args 0) (args 1) (args 2)⟩),
   AppView.binary Source.defaultName arrayDefault,
   AppView.binary Source.headerName header,
   AppView.binary Source.assocEqualName Environment.assocEqual,
   AppView.binary Source.assocKeywordName assocKeyword,
   AppView.binary Source.eqName Object.equal,
   AppView.unary Source.nullName Object.logicalNot,
   AppView.unary Source.notName Object.logicalNot,
   AppView.unary Source.endpName atom,
   AppView.unary Source.atomName atom,
   AppView.unary ⟨"COMMON-LISP", "CONSP"⟩ (fun x => .ofBool x.consp),
   AppView.unary ⟨"COMMON-LISP", "CAR"⟩ Object.car,
   AppView.unary ⟨"COMMON-LISP", "CDR"⟩ Object.cdr]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm
