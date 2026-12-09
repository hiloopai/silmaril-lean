module

public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp

open Standard Translated Status

def operations : List (Name × AppView.Operation) :=
  [AppView.unary Rip.readName Rip.read,
   AppView.unary Source.n16Name n16,
   AppView.unary Source.n32Name n32] ++ AddressSize.operations

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp
