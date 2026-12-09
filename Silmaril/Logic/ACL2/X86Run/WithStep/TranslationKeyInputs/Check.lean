module

public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs

open Standard Object Translated Status

/-- Interpret the projected continuation by the existing checked binder evaluation. -/
def checkedBinder (args : Fin 12 → Object) : Object :=
  CacheKeyBinder.eval CacheKeyBinder.Source.selectFormals CacheKeyBinder.Source.select (by decide) args

def operations : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "RFLAGS"⟩ rflags,
   AppView.unary ⟨"X86ISA", "RFLAGS$A"⟩ rflags,
   AppView.unary ⟨"X86ISA", "RFLAGSBITS->AC$INLINE"⟩ acBit,
   AppView.unary ⟨"X86ISA", "RFLAGSBITS-FIX$INLINE"⟩ (loghead (integer 32)),
   AppView.unary ⟨"X86ISA", "IA32_EFERBITS->NXE$INLINE"⟩ nxeBit,
   AppView.unary ⟨"X86ISA", "IA32_EFERBITS-FIX$INLINE"⟩ OperationMode.n12,
   AppView.unary ⟨"X86ISA", "N12$INLINE"⟩ OperationMode.n12,
   AppView.binary ⟨"X86ISA", "MSRI"⟩ OperationMode.msr,
   AppView.binary ⟨"ACL2", "LOGEXT"⟩ Rip.logext,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ loghead,
   AppView.binary ⟨"ACL2", "LOGTAIL$INLINE"⟩ logtail,
   (⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩,
     ⟨3, fun args => partSelectWidthLow (args 0) (args 1) (args 2)⟩),
   (AppView.Source.xrName, ⟨3, fun args => persistentRead (args 0) (args 1) (args 2)⟩),
   (Source.checkedBinderName, ⟨12, checkedBinder⟩)]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs
