-- Generated from the certified ACL2 8.7 logical PML4 fields and binders.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Source

open Standard Translated

def pageUserFormals : List Name := [⟨"X86ISA", "ENTRY"⟩]
def pageUser : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "ENTRY"⟩]
    (.call ⟨"X86ISA", "IA32E-PAGE-TABLESBITS->U/S$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "ENTRY"⟩]))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "PAGE-USER-SUPERVISOR"⟩),
      .var ⟨"X86ISA", "ENTRY"⟩])

def pageWriteFormals : List Name := [⟨"X86ISA", "ENTRY"⟩]
def pageWrite : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "ENTRY"⟩]
    (.call ⟨"X86ISA", "IA32E-PAGE-TABLESBITS->R/W$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "ENTRY"⟩]))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "PAGE-READ-WRITE"⟩),
      .var ⟨"X86ISA", "ENTRY"⟩])

def pageExecuteDisableFormals : List Name := [⟨"X86ISA", "ENTRY"⟩]
def pageExecuteDisable : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "ENTRY"⟩]
    (.call ⟨"X86ISA", "IA32E-PAGE-TABLESBITS->XD$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "ENTRY"⟩]))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "PAGE-EXECUTE-DISABLE"⟩),
      .var ⟨"X86ISA", "ENTRY"⟩])

def entryUserFormals : List Name := [⟨"ACL2", "X"⟩]
def entryUser : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (2))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "IA32E-PAGE-TABLESBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def entryWriteFormals : List Name := [⟨"ACL2", "X"⟩]
def entryWrite : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (1))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "IA32E-PAGE-TABLESBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def entryExecuteDisableFormals : List Name := [⟨"ACL2", "X"⟩]
def entryExecuteDisable : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (63))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "IA32E-PAGE-TABLESBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def entryPdptFormals : List Name := [⟨"ACL2", "X"⟩]
def entryPdpt : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (40)),
        .quote (.integer (12))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "IA32E-PML4EBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def fixTableFormals : List Name := [⟨"ACL2", "X"⟩]
def fixTable : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (64)),
      .var ⟨"ACL2", "X"⟩])

def fixPml4Formals : List Name := [⟨"ACL2", "X"⟩]
def fixPml4 : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (64)),
      .var ⟨"ACL2", "X"⟩])

def permissionFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩]
def permission : Raw :=
  .call ⟨"X86ISA", "PAGING-ENTRY-NO-PAGE-FAULT-P"⟩
    (RawArgs.ofList [
      .quote (.integer (3)),
      .var ⟨"X86ISA", "LIN-ADDR"⟩,
      .var ⟨"X86ISA", "ENTRY"⟩,
      .call ⟨"X86ISA", "PAGE-USER-SUPERVISOR"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "ENTRY"⟩]),
      .call ⟨"X86ISA", "PAGE-READ-WRITE"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "ENTRY"⟩]),
      .call ⟨"X86ISA", "PAGE-EXECUTE-DISABLE"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "ENTRY"⟩]),
      .var ⟨"X86ISA", "WP"⟩,
      .var ⟨"X86ISA", "SMEP"⟩,
      .var ⟨"X86ISA", "SMAP"⟩,
      .var ⟨"X86ISA", "AC"⟩,
      .var ⟨"X86ISA", "NXE"⟩,
      .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
      .var ⟨"X86ISA", "R-W-X"⟩,
      .var ⟨"X86ISA", "CPL"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def nextCallFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"ACL2", "MV"⟩, ⟨"ACL2", "OUTSIDE-PROJECTION"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩]
def nextCall : Raw :=
  .ite
    (.call ⟨"ACL2", "MV-NTH"⟩
      (RawArgs.ofList [
        .quote (.integer (0)),
        .var ⟨"ACL2", "MV"⟩]))
    (.var ⟨"ACL2", "OUTSIDE-PROJECTION"⟩)
    (.call ⟨"X86ISA", "IA32E-LA-TO-PA-PAGE-DIR-PTR-TABLE"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "LIN-ADDR"⟩,
        .call ⟨"COMMON-LISP", "ASH"⟩
          (RawArgs.ofList [
            .call ⟨"X86ISA", "IA32E-PML4EBITS->PDPT$INLINE"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "ENTRY"⟩]),
            .quote (.integer (12))]),
        .call ⟨"X86ISA", "PAGE-USER-SUPERVISOR"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "ENTRY"⟩]),
        .call ⟨"X86ISA", "PAGE-READ-WRITE"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "ENTRY"⟩]),
        .call ⟨"X86ISA", "PAGE-EXECUTE-DISABLE"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "ENTRY"⟩]),
        .var ⟨"X86ISA", "WP"⟩,
        .var ⟨"X86ISA", "SMEP"⟩,
        .var ⟨"X86ISA", "SMAP"⟩,
        .var ⟨"X86ISA", "AC"⟩,
        .var ⟨"X86ISA", "NXE"⟩,
        .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
        .var ⟨"X86ISA", "R-W-X"⟩,
        .var ⟨"X86ISA", "CPL"⟩,
        .call ⟨"ACL2", "MV-NTH"⟩
          (RawArgs.ofList [
            .quote (.integer (2)),
            .var ⟨"ACL2", "MV"⟩])]))

def observations : List (Object × Object × Object × Object × Object × Object × Object × Object) := [
  (Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (2), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0)),
  (Object.integer (4), Object.integer (1), Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (6), Object.integer (1), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (1), Object.integer (0), Object.integer (0)),
  (Object.integer (9223372036854775808), Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0)),
  (Object.integer (9223372036854775814), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (0)),
  (Object.integer (320255973498880), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (78187493530)),
  (Object.integer (4503599627370495), Object.integer (1), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (1), Object.integer (0), Object.integer (1099511627775)),
  (Object.integer (4503599627370496), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (18446744073709551615), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1099511627775)),
  (Object.integer (18446744073709551622), Object.integer (1), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (1), Object.integer (0), Object.integer (0)),
  (Object.integer (-1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1099511627775)),
  (Object.nil, Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENTRY"⟩).get (by decide)), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.rational (Rat.divInt (3) 2), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "ENTRY"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0))]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Source
