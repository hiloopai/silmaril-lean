module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup

open Standard Object Translated Status

def operations : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"ACL2", "HONS-EQUAL"⟩ equal,
   AppView.binary ⟨"ACL2", "HONS-ASSOC-EQUAL"⟩ honsAssocEqual,
   AppView.binary ⟨"ACL2", "HONS-GET"⟩ honsAssocEqual,
   AppView.unary ⟨"COMMON-LISP", "ATOM"⟩ (fun x => ofBool (!x.consp)),
   AppView.unary ⟨"COMMON-LISP", "CONSP"⟩ (fun x => ofBool x.consp),
   AppView.unary ⟨"COMMON-LISP", "CAR"⟩ car,
   AppView.unary ⟨"COMMON-LISP", "CDR"⟩ cdr,
   AppView.unary ⟨"X86ISA", "TLB"⟩ readCache,
   AppView.unary ⟨"X86ISA", "TLB$A"⟩ readCache,
   (AppView.Source.xrName, ⟨3, fun args => persistentRead (args 0) (args 1) (args 2)⟩)] ++
     CachedAddressResult.operations

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup
