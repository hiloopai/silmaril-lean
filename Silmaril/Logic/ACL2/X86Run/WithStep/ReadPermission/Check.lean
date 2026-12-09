module

public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission

open Standard Object Translated Status

def operations : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->R$INLINE"⟩ descriptorR,
   AppView.unary ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS-FIX"⟩ (loghead (integer 16)),
   AppView.binary ⟨"COMMON-LISP", "EQ"⟩ Object.equal,
   AppView.binary ⟨"COMMON-LISP", "/="⟩ (fun x y => (x.equal y).logicalNot),
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ Object.logicalNot] ++ AddressSize.operations

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission
