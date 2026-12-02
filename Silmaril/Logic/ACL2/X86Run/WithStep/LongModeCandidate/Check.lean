module

public import Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate

open Standard Object Translated Status

def operations : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"COMMON-LISP", "EQL"⟩ Object.eql,
   AppView.binary ⟨"ACL2", "MV-NTH"⟩ Object.mvNth,
   AppView.unary ⟨"ACL2", "HIDE"⟩ id,
   AppView.unary ⟨"X86ISA", "I64$INLINE"⟩ signed64,
   AppView.unary ⟨"X86ISA", "N64$INLINE"⟩ Timestamp.narrow,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ Object.loghead,
   AppView.binary ⟨"ACL2", "LOGEXT"⟩ Rip.logext,
   AppView.binary OperationMode.Source.msrName OperationMode.msr]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate
