module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult

open Standard Object Translated Status

def operations : List (Name × AppView.Operation) :=
  [(Rip.Source.logappName, ⟨3, fun args => Rip.logapp (args 0) (args 1) (args 2)⟩)]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult
