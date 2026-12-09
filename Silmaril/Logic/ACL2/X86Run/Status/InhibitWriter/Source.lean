-- Generated from the pinned inhibit-writer fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Source

open Standard Translated

def writeName : Name := ⟨"X86ISA", "!INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩
def writeFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86"⟩]
def write : Raw :=
  .call ⟨"X86ISA", "!INHIBIT-INTERRUPTS-ONE-INSTRUCTION$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def writeAName : Name := ⟨"X86ISA", "!INHIBIT-INTERRUPTS-ONE-INSTRUCTION$A"⟩
def writeAFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86$A"⟩]
def writeA : Raw :=
  .call ⟨"X86ISA", "XW"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def xwName : Name := ⟨"X86ISA", "XW"⟩
def xwFormals : List Name := [⟨"RSTOBJ2", "FLD"⟩, ⟨"RSTOBJ2", "INDEX"⟩, ⟨"RSTOBJ2", "VAL"⟩, ⟨"X86ISA", "X86$A"⟩]
def xw : Raw :=
  .call ⟨"X86ISA", "X86REC-SET"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .var ⟨"RSTOBJ2", "FLD"⟩,
          .var ⟨"RSTOBJ2", "INDEX"⟩]),
      .var ⟨"RSTOBJ2", "VAL"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def setRecordName : Name := ⟨"X86ISA", "X86REC-SET"⟩
def setRecordFormals : List Name := [⟨"ACL2", "K"⟩, ⟨"ACL2", "V"⟩, ⟨"ACL2", "R"⟩]
def setRecord : Raw :=
  .lambda [⟨"RSTOBJ2", "REC"⟩, ⟨"ACL2", "V"⟩, ⟨"ACL2", "K"⟩]
    (.lambda [⟨"RSTOBJ2", "REC1"⟩, ⟨"ACL2", "K"⟩, ⟨"ACL2", "V"⟩, ⟨"RSTOBJ2", "REC"⟩]
      (.lambda [⟨"RSTOBJ2", "BAD"⟩, ⟨"RSTOBJ2", "REC1"⟩, ⟨"ACL2", "V"⟩, ⟨"ACL2", "K"⟩]
        (.lambda [⟨"RSTOBJ2", "NEW-REC1"⟩, ⟨"RSTOBJ2", "BAD"⟩]
          (.ite
            (.var ⟨"RSTOBJ2", "NEW-REC1"⟩)
            (.call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"RSTOBJ2", "NEW-REC1"⟩,
                .var ⟨"RSTOBJ2", "BAD"⟩]))
            (.var ⟨"RSTOBJ2", "BAD"⟩))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "X86REC-SET1"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "K"⟩,
                .call ⟨"X86ISA", "X86-ELEM-FIX-TOP"⟩
                  (RawArgs.ofList [
                    .var ⟨"ACL2", "K"⟩,
                    .var ⟨"ACL2", "V"⟩]),
                .var ⟨"RSTOBJ2", "REC1"⟩]),
            .var ⟨"RSTOBJ2", "BAD"⟩]))
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "CDR"⟩
            (RawArgs.ofList [
              .var ⟨"RSTOBJ2", "REC"⟩]),
          .var ⟨"RSTOBJ2", "REC1"⟩,
          .var ⟨"ACL2", "V"⟩,
          .var ⟨"ACL2", "K"⟩]))
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CAR"⟩
          (RawArgs.ofList [
            .var ⟨"RSTOBJ2", "REC"⟩]),
        .var ⟨"ACL2", "K"⟩,
        .var ⟨"ACL2", "V"⟩,
        .var ⟨"RSTOBJ2", "REC"⟩]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "X86REC-TO-MTR"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "R"⟩]),
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"ACL2", "K"⟩])

def fixTopName : Name := ⟨"X86ISA", "X86-ELEM-FIX-TOP"⟩
def fixTopFormals : List Name := [⟨"RSTOBJ2", "KEY"⟩, ⟨"ACL2", "X"⟩]
def fixTop : Raw :=
  .call ⟨"X86ISA", "X86-ELEM-FIX"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CAR"⟩
        (RawArgs.ofList [
          .var ⟨"RSTOBJ2", "KEY"⟩]),
      .var ⟨"ACL2", "X"⟩])

def observations : List (Object × Object × Object) := [
  (Object.nil, Object.nil, Object.nil),
  (Object.truth, Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)]]),
  (Object.integer (0), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)]]),
  (Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)]], Object.nil),
  (Object.truth, Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)]]),
  (Object.nil, Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))),
  (Object.integer (0), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)))),
  (Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.integer (7))]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.integer (7))]]),
  (Object.truth, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.integer (7))]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)], Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.integer (7))]]),
  (Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))))]

end Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Source
