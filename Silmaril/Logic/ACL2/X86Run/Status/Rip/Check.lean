module

public import Silmaril.Logic.ACL2.X86Run.Status.Rip.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.Rip.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check
public import Silmaril.Logic.ACL2.Standard.BitSelection.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Rip

open Standard Translated Object

/-- LOGAPP follows the ACL2 low-bit and integer-fixed high-part arithmetic. -/
def logapp (width low high : Object) : Object :=
  (loghead width low).binaryAdd (high.ifix.binaryMul (BitSelection.Source.expt2 width))

def logext (width value : Object) : Object :=
  let index := (integer (-1)).binaryAdd width
  logapp index value (if index.logbitp value = .nil then integer 0 else integer (-1))

/-- The selected RIP writer fix, checked separately from the installed reader. -/
def fix (value : Object) : Object := logext (integer 48) value.ifix

def operations : List (Name × AppView.Operation) :=
  [AppView.unary Source.readAName read,
   AppView.binary Source.logextName logext,
   (Source.logappName, ⟨3, fun args => logapp (args 0) (args 1) (args 2)⟩),
   AppView.unary Source.ifixName Object.ifix,
   AppView.unary ⟨"COMMON-LISP", "INTEGERP"⟩ (fun x => ofBool x.integerp),
   AppView.binary ⟨"COMMON-LISP", "LOGBITP"⟩ Object.logbitp,
   AppView.binary ⟨"ACL2", "BINARY-*"⟩ Object.binaryMul,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ Object.loghead,
   AppView.unary ⟨"ACL2", "EXPT2$INLINE"⟩ BitSelection.Source.expt2] ++ AppView.operations

def eval (scope : List Name) (body : Raw)
    (h : (lower (AppView.signatureOf operations) scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower (AppView.signatureOf operations) scope body).get h).eval
    (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.Status.Rip
