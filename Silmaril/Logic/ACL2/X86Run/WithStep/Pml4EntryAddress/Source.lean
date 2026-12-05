-- Generated from the pinned logical PML4 entry-address and read binders.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Source

open Standard Translated

def addressFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "BASE-ADDR"⟩]
def address : Raw :=
  .ite
    (.ite
      (.call ⟨"ACL2", "UNSIGNED-BYTE-P"⟩
        (RawArgs.ofList [
          .quote (.integer (52)),
          .var ⟨"X86ISA", "BASE-ADDR"⟩]))
      (.call ⟨"COMMON-LISP", "EQUAL"⟩
        (RawArgs.ofList [
          .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
            (RawArgs.ofList [
              .quote (.integer (12)),
              .var ⟨"X86ISA", "BASE-ADDR"⟩]),
          .quote (.integer (0))]))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (.call ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .call ⟨"BITOPS", "PART-SELECT-LOW-HIGH$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "LIN-ADDR"⟩,
            .quote (.integer (39)),
            .quote (.integer (47))]),
        .var ⟨"X86ISA", "BASE-ADDR"⟩,
        .quote (.integer (9)),
        .quote (.integer (3))]))
    (.quote (.integer (0)))

def fixBaseFormals : List Name := [⟨"X86ISA", "BASE-ADDR"⟩]
def fixBase : Raw :=
  .call ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (0)),
      .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
        (RawArgs.ofList [
          .quote (.integer (52)),
          .var ⟨"X86ISA", "BASE-ADDR"⟩]),
      .quote (.integer (12)),
      .quote (.integer (0))])

def readFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "BASE-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
def read : Raw :=
  .lambda [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "BASE-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
    (.lambda [⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
      (.call ⟨"X86ISA", "RM-LOW-64"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
          .var ⟨"X86ISA", "X86"⟩]))
      (RawArgs.ofList [
        .call ⟨"X86ISA", "PML4-TABLE-ENTRY-ADDR$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "LIN-ADDR"⟩,
            .var ⟨"X86ISA", "BASE-ADDR"⟩]),
        .var ⟨"X86ISA", "X86"⟩]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "LOGEXT"⟩
        (RawArgs.ofList [
          .quote (.integer (48)),
          .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
            (RawArgs.ofList [
              .quote (.integer (48)),
              .var ⟨"X86ISA", "LIN-ADDR"⟩])]),
      .call ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩
        (RawArgs.ofList [
          .quote (.integer (0)),
          .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
            (RawArgs.ofList [
              .quote (.integer (52)),
              .var ⟨"X86ISA", "BASE-ADDR"⟩]),
          .quote (.integer (12)),
          .quote (.integer (0))]),
      .var ⟨"X86ISA", "X86"⟩])

def observations : List (Object × Object × Object × Object × Object × Object × Object) := [
  (Object.integer (0), Object.integer (20015998341120), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (20015998341120), Object.integer (0), Object.integer (20015998341120), Object.cons (Object.integer (20015998341120)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.integer (1), Object.integer (4096), Object.nil, Object.integer (4096), Object.integer (1), Object.integer (4096), Object.ofList [Object.integer (4096)]),
  (Object.integer (549755813888), Object.integer (20015998341120), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "STATE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (20015998341128), Object.integer (549755813888), Object.integer (20015998341120), Object.cons (Object.integer (20015998341128)) (Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "STATE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))))),
  (Object.integer (140737488355327), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (2040), Object.integer (140737488355327), Object.integer (0), Object.cons (Object.integer (2040)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.integer (-140737488355328), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (2048), Object.integer (-140737488355328), Object.integer (0), Object.cons (Object.integer (2048)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.integer (140737488355328), Object.integer (20015998341120), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (20015998343168), Object.integer (-140737488355328), Object.integer (20015998341120), Object.cons (Object.integer (20015998343168)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.integer (-1), Object.integer (4503599627366400), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (4503599627370488), Object.integer (-1), Object.integer (4503599627366400), Object.cons (Object.integer (4503599627370488)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.integer (-1), Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (0), Object.integer (-1), Object.integer (4503599627366400), Object.cons (Object.integer (4503599627370488)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.integer (549755813888), Object.integer (4523615625711616), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (0), Object.integer (549755813888), Object.integer (20015998341120), Object.cons (Object.integer (20015998341128)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.integer (-1), Object.integer (20015998341121), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (0), Object.integer (-1), Object.integer (20015998341120), Object.cons (Object.integer (20015998345208)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.integer (20015998341120), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (20015998341120), Object.integer (0), Object.integer (20015998341120), Object.cons (Object.integer (20015998341120)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.rational (Rat.divInt (3) 2), Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (0), Object.integer (0), Object.integer (4503599627366400), Object.cons (Object.integer (4503599627366400)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BASE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (0), Object.integer (17), Object.integer (0), Object.cons (Object.integer (0)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.integer (17), Object.rational (Rat.divInt (3) 2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (0), Object.integer (17), Object.integer (0), Object.cons (Object.integer (0)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)))),
  (Object.integer (17), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "BASE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "STATE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (0), Object.integer (17), Object.integer (0), Object.cons (Object.integer (0)) (Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "STATE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))))]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Source
