module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns

open Standard Object Translated Status

def operations (calls : Calls) : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "PAGE-PRESENT"⟩ calls.present,
   AppView.unary ⟨"X86ISA", "ACCESSED-BIT"⟩ calls.accessed,
   AppView.unary ⟨"X86ISA", "SET-ACCESSED-BIT"⟩ calls.setAccessed,
   AppView.binary ⟨"X86ISA", "RM-LOW-64"⟩ calls.read,
   (⟨"X86ISA", "WM-LOW-64"⟩, ⟨3, fun args => calls.write (args 0) (args 1) (args 2)⟩),
   AppView.binary ⟨"ACL2", "MV-NTH"⟩ mvNth]

def signature (calls : Calls) : Signature := AppView.signatureOf (operations calls)

def eval (calls : Calls) (scope : List Name) (body : Raw)
    (h : (lower (signature calls) scope body).isSome = true) (args : Fin scope.length → Object) :
    Object :=
  ((lower (signature calls) scope body).get h).eval (AppView.interpretationOf (operations calls)) args

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns
