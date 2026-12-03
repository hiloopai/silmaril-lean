module

public import Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead

open Standard Object Translated Status

def operations : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "APP-VIEW"⟩ appView,
   AppView.binary ⟨"X86ISA", "MEMI"⟩ PeripheralClock.readByte,
   AppView.binary ⟨"X86ISA", "RM-LOW-32$INLINE"⟩ read32,
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ logicalNot,
   AppView.unary ⟨"ACL2", "IFIX"⟩ ifix,
   AppView.binary ⟨"ACL2", "BINARY-+"⟩ binaryAdd,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ loghead,
   AppView.binary ⟨"COMMON-LISP", "ASH"⟩ ash,
   AppView.binary ⟨"ACL2", "BINARY-LOGIOR"⟩ binaryLogior]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead
