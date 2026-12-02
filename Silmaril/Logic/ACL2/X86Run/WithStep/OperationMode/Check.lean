module

public import Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode

open Standard Translated Status

def operations : List (Name × AppView.Operation) :=
  [AppView.unary Source.mode64Name mode64,
   AppView.binary Source.msrName msr,
   AppView.binary Source.msrAName msr,
   AppView.unary Source.n12Name n12,
   AppView.unary Source.descriptorLName descriptorL,
   AppView.unary Source.eferLmaName eferLma,
   AppView.unary Source.eferFixName n12] ++ AddressSize.operations

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode
