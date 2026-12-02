module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Sib.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Sib.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Sib

open Standard Translated Status

def operations : List (Name × AppView.Operation) :=
  [AppView.unary Source.modFieldName modField,
   AppView.unary Source.rmFieldName rmField,
   AppView.unary Source.fixByteName fixByte,
   (⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩, ⟨3, fun args =>
     (args 0).partSelectWidthLow (args 1) (args 2)⟩),
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ Object.loghead,
   AppView.binary ⟨"COMMON-LISP", "EQL"⟩ Object.eql,
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ Object.logicalNot]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.Sib
