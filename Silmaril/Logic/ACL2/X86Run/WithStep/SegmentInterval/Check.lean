module

public import Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval

open Standard Object Translated Status

def operations : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"ACL2", "BINARY-+"⟩ Object.binaryAdd,
   AppView.binary ⟨"ACL2", "MV-NTH"⟩ Object.mvNth,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ Object.loghead,
   AppView.binary ⟨"COMMON-LISP", "<"⟩ Object.less,
   AppView.binary ⟨"COMMON-LISP", "CONS"⟩ Object.cons,
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ Object.logicalNot,
   AppView.unary ⟨"X86ISA", "N32$INLINE"⟩ ReadIp.n32]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval
