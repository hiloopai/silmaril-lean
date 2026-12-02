module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder

open Standard Object Translated Status

def logicalFastKey (args : Fin 9 → Object) : Object :=
  TlbKey.eval TlbKey.Source.fastFormals TlbKey.Source.fast (by decide) args

def operations : List (Name × AppView.Operation) :=
  [(⟨"X86ISA", "TLB-KEY-FAST"⟩, ⟨9, logicalFastKey⟩),
   AppView.binary ⟨"COMMON-LISP", "EQL"⟩ eql] ++ CacheLookup.operations

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder
