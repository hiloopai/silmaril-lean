module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields

open Standard Object Translated Status

def operations (check : Call 15) (walk : Call 14) : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "PAGE-USER-SUPERVISOR"⟩ (field 1 2),
   AppView.unary ⟨"X86ISA", "PAGE-READ-WRITE"⟩ (field 1 1),
   AppView.unary ⟨"X86ISA", "PAGE-EXECUTE-DISABLE"⟩ (field 1 63),
   AppView.unary ⟨"X86ISA", "IA32E-PAGE-TABLESBITS->U/S$INLINE"⟩ (field 1 2),
   AppView.unary ⟨"X86ISA", "IA32E-PAGE-TABLESBITS->R/W$INLINE"⟩ (field 1 1),
   AppView.unary ⟨"X86ISA", "IA32E-PAGE-TABLESBITS->XD$INLINE"⟩ (field 1 63),
   AppView.unary ⟨"X86ISA", "IA32E-PML4EBITS->PDPT$INLINE"⟩ (field 40 12),
   AppView.unary ⟨"X86ISA", "IA32E-PAGE-TABLESBITS-FIX"⟩ fixEntry,
   AppView.unary ⟨"X86ISA", "IA32E-PML4EBITS-FIX"⟩ fixEntry,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ loghead,
   AppView.binary ⟨"COMMON-LISP", "ASH"⟩ ash,
   AppView.binary ⟨"ACL2", "MV-NTH"⟩ mvNth,
   (⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩,
     ⟨3, fun args => (args 0).partSelectWidthLow (args 1) (args 2)⟩),
   (⟨"X86ISA", "PAGING-ENTRY-NO-PAGE-FAULT-P"⟩, ⟨15, check⟩),
   (⟨"X86ISA", "IA32E-LA-TO-PA-PAGE-DIR-PTR-TABLE"⟩, ⟨14, walk⟩)]

def signature (check : Call 15) (walk : Call 14) : Signature :=
  AppView.signatureOf (operations check walk)

def eval (check : Call 15) (walk : Call 14) (scope : List Name) (body : Raw)
    (h : (lower (signature check walk) scope body).isSome = true) (args : Fin scope.length → Object) :
    Object :=
  ((lower (signature check walk) scope body).get h).eval
    (AppView.interpretationOf (operations check walk)) args

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields
