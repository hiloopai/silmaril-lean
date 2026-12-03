-- Generated from the certified ACL2 8.7 logical PML4 marking calls.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Source

open Standard Translated

def presentFormals : List Name := [⟨"X86ISA", "ENTRY"⟩]
def present : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "ENTRY"⟩]
    (.call ⟨"X86ISA", "IA32E-PAGE-TABLESBITS->P$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "ENTRY"⟩]))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "PAGE-PRESENT"⟩),
      .var ⟨"X86ISA", "ENTRY"⟩])

def accessedFormals : List Name := [⟨"X86ISA", "ENTRY"⟩]
def accessed : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "ENTRY"⟩]
    (.call ⟨"X86ISA", "IA32E-PAGE-TABLESBITS->A$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "ENTRY"⟩]))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "ACCESSED-BIT"⟩),
      .var ⟨"X86ISA", "ENTRY"⟩])

def presentFieldFormals : List Name := [⟨"ACL2", "X"⟩]
def presentField : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (0))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "IA32E-PAGE-TABLESBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def accessedFieldFormals : List Name := [⟨"ACL2", "X"⟩]
def accessedField : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (5))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "IA32E-PAGE-TABLESBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def setAccessedFormals : List Name := [⟨"X86ISA", "ENTRY"⟩]
def setAccessed : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "ENTRY"⟩]
    (.call ⟨"X86ISA", "!IA32E-PAGE-TABLESBITS->A$INLINE"⟩
      (RawArgs.ofList [
        .quote (.integer (1)),
        .var ⟨"X86ISA", "ENTRY"⟩]))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "SET-ACCESSED-BIT"⟩),
      .var ⟨"X86ISA", "ENTRY"⟩])

def setFieldFormals : List Name := [⟨"ACL2", "A"⟩, ⟨"ACL2", "X"⟩]
def setField : Raw :=
  .lambda [⟨"ACL2", "A"⟩, ⟨"ACL2", "X"⟩]
    (.lambda [⟨"ACL2", "X"⟩, ⟨"ACL2", "A"⟩]
      (.call ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "A"⟩,
          .var ⟨"ACL2", "X"⟩,
          .quote (.integer (1)),
          .quote (.integer (5))]))
      (RawArgs.ofList [
        .call ⟨"X86ISA", "IA32E-PAGE-TABLESBITS-FIX"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]),
        .var ⟨"ACL2", "A"⟩]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "BFIX$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "A"⟩]),
      .var ⟨"ACL2", "X"⟩])

def writeFormals : List Name := [⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "X86"⟩]
def write : Raw :=
  .call ⟨"X86ISA", "WM-LOW-64"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
      .call ⟨"X86ISA", "SET-ACCESSED-BIT"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "ENTRY"⟩]),
      .var ⟨"X86ISA", "X86"⟩])

def fieldObservations : List (Object × Object × Object × Object × Object × Object × Object × Object) := [
  (Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (32), Object.integer (0)),
  (Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (33), Object.integer (33)),
  (Object.integer (0), Object.integer (33), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (33), Object.integer (1)),
  (Object.integer (1), Object.integer (32), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (32), Object.integer (32)),
  (Object.integer (1), Object.integer (-1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (18446744073709551615), Object.integer (18446744073709551615)),
  (Object.integer (2), Object.integer (33), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (33), Object.integer (1)),
  (Object.integer (-1), Object.integer (33), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (33), Object.integer (1)),
  (Object.rational (Rat.divInt (3) 2), Object.integer (33), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (33), Object.integer (1)),
  (Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENTRY"⟩).get (by decide)), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (32), Object.integer (0)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BIT"⟩).get (by decide)), Object.rational (Rat.divInt (3) 2), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (32), Object.integer (0)),
  (Object.integer (1), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "ENTRY"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (32), Object.integer (32)),
  (Object.integer (0), Object.integer (18446744073709551649), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (33), Object.integer (1)),
  (Object.integer (1), Object.integer (18446744073709551616), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (32), Object.integer (32))]

def writeObservations : List (Object × Object × Object × Object) := [
  (Object.integer (16), Object.integer (81985529216486895), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (16))) (Object.integer (239)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (17))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (18))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (19))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (20))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (21))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (22))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (23))) (Object.integer (1))]]),
  (Object.integer (16), Object.integer (1), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (17))) (Object.integer (12))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (16))) (Object.integer (33))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))),
  (Object.integer (16), Object.integer (0), Object.nil, Object.nil),
  (Object.integer (16), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))),
  (Object.integer (16), Object.integer (-1), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (16))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (17))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (18))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (19))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (20))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (21))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (22))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (23))) (Object.integer (255))]]),
  (Object.integer (33), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENTRY"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (33))) (Object.integer (32))]]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.integer (1), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (0))) (Object.integer (33))]]),
  (Object.integer (17), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "ENTRY"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (17))) (Object.integer (32))]])]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Source
