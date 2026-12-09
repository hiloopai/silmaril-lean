module

public import Silmaril.Logic.ACL2.X86Run.Status.MsWriter.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.MsWriter.Source
public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.MsWriter

open Standard Translated

def operations (fix : Object → Object → Object) : List (Name × AppView.Operation) :=
  AppView.binary Source.writeAName write :: InhibitWriter.operations fix

def eval (fix : Object → Object → Object) (scope : List Name) (body : Raw)
    (h : (lower (AppView.signatureOf (operations fix)) scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower (AppView.signatureOf (operations fix)) scope body).get h).eval
    (AppView.interpretationOf (operations fix)) args

end Silmaril.Logic.ACL2.X86Run.Status.MsWriter
