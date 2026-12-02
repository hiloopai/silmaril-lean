module

public import Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check
public import Silmaril.Logic.ACL2.Standard.BitSelection.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters

open Standard Translated Status Object

def operations : List (Name × AppView.Operation) :=
  [AppView.unary Source.byteFixName (loghead (integer 8)),
   AppView.unary Source.evexFixName (loghead (integer 32)),
   AppView.unary Source.vexFixName (loghead (integer 24)),
   (Source.partInstallName, ⟨4, fun args => partInstallWidthLow (args 0) (args 1) (args 2) (args 3)⟩),
   AppView.unary Source.logmaskName logmask,
   AppView.unary Source.ifixName Object.ifix,
   AppView.unary Source.nfixName Object.nfix,
   AppView.unary ⟨"ACL2", "EXPT2$INLINE"⟩ BitSelection.Source.expt2,
   AppView.unary ⟨"COMMON-LISP", "INTEGERP"⟩ (fun x => ofBool x.integerp),
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ Object.logicalNot,
   AppView.unary ⟨"COMMON-LISP", "LOGNOT"⟩ Object.lognot,
   AppView.binary ⟨"COMMON-LISP", "<"⟩ Object.less,
   AppView.binary ⟨"COMMON-LISP", "ASH"⟩ Object.ash,
   AppView.binary ⟨"ACL2", "BINARY-LOGAND"⟩ Object.binaryLogand,
   AppView.binary ⟨"ACL2", "BINARY-LOGIOR"⟩ Object.binaryLogior,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ Object.loghead]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters
