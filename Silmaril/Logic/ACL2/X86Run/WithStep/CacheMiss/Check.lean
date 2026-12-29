module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss

open Standard Object Translated Status

def operations (walk : Walk) (insert : Insert) : List (Name × AppView.Operation) :=
  [(⟨"X86ISA", "IA32E-LA-TO-PA-WITHOUT-TLB"⟩, ⟨3, fun args => walk (args 0) (args 1) (args 2)⟩),
   AppView.binary ⟨"X86ISA", "!TLB"⟩ insert,
   (⟨"ACL2", "HONS-ACONS"⟩, ⟨3, fun args => honsAcons (args 0) (args 1) (args 2)⟩),
   AppView.binary ⟨"ACL2", "MV-NTH"⟩ mvNth,
   AppView.binary ⟨"ACL2", "LOGTAIL$INLINE"⟩ logtail] ++ CachedAddressResult.operations

def signature (walk : Walk) (insert : Insert) : Signature := AppView.signatureOf (operations walk insert)

def eval (walk : Walk) (insert : Insert) (scope : List Name) (body : Raw)
    (h : (lower (signature walk insert) scope body).isSome = true) (args : Fin scope.length → Object) : Object :=
  ((lower (signature walk insert) scope body).get h).eval (AppView.interpretationOf (operations walk insert)) args

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss
