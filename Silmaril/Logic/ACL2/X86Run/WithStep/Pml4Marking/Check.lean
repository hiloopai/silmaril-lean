module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check
public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking

open Standard Object Translated Status

def operations : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "IA32E-PAGE-TABLESBITS-FIX"⟩ Pml4EntryFields.fixEntry,
   AppView.unary ⟨"ACL2", "BFIX$INLINE"⟩ TlbKey.bitFix,
   AppView.unary ⟨"X86ISA", "IA32E-PAGE-TABLESBITS->P$INLINE"⟩ present,
   AppView.unary ⟨"X86ISA", "IA32E-PAGE-TABLESBITS->A$INLINE"⟩ accessed,
   AppView.binary ⟨"X86ISA", "!IA32E-PAGE-TABLESBITS->A$INLINE"⟩ setField,
   AppView.unary ⟨"X86ISA", "SET-ACCESSED-BIT"⟩ setAccessed,
   (⟨"X86ISA", "WM-LOW-64"⟩, ⟨3, fun args => PeripheralWrite.write64 (args 0) (args 1) (args 2)⟩),
   (⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩,
     ⟨3, fun args => (args 0).partSelectWidthLow (args 1) (args 2)⟩),
   (⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩,
     ⟨4, fun args => partInstallWidthLow (args 0) (args 1) (args 2) (args 3)⟩)]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking
