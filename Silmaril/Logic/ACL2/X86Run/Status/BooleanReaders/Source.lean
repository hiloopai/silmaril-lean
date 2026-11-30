-- Generated from the pinned Boolean reader and inhibit-reader fixtures.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders.Source

open Standard Translated

def enablePeripheralsName : Name := ⟨"X86ISA", "ENABLE-PERIPHERALS"⟩
def enablePeripheralsFormals : List Name := [⟨"X86ISA", "X86"⟩]
def enablePeripherals : Raw :=
  .call ⟨"X86ISA", "ENABLE-PERIPHERALS$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def enablePeripheralsAName : Name := ⟨"X86ISA", "ENABLE-PERIPHERALS$A"⟩
def enablePeripheralsAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def enablePeripheralsA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def handleExceptionsName : Name := ⟨"X86ISA", "HANDLE-EXCEPTIONS"⟩
def handleExceptionsFormals : List Name := [⟨"X86ISA", "X86"⟩]
def handleExceptions : Raw :=
  .call ⟨"X86ISA", "HANDLE-EXCEPTIONS$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def handleExceptionsAName : Name := ⟨"X86ISA", "HANDLE-EXCEPTIONS$A"⟩
def handleExceptionsAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def handleExceptionsA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def inhibitInterruptsName : Name := ⟨"X86ISA", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩
def inhibitInterruptsFormals : List Name := [⟨"X86ISA", "X86"⟩]
def inhibitInterrupts : Raw :=
  .call ⟨"X86ISA", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def inhibitInterruptsAName : Name := ⟨"X86ISA", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION$A"⟩
def inhibitInterruptsAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def inhibitInterruptsA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def setEntriesName : Name := ⟨"X86ISA", "X86REC-SET1"⟩
def setEntriesFormals : List Name := [⟨"ACL2", "K"⟩, ⟨"ACL2", "V"⟩, ⟨"ACL2", "R"⟩]
def setEntries : Raw :=
  .ite
    (.ite
      (.call ⟨"COMMON-LISP", "ENDP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "R"⟩]))
      (.call ⟨"COMMON-LISP", "ENDP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "R"⟩]))
      (.call ⟨"ACL2", "<<"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "K"⟩,
          .call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .call ⟨"COMMON-LISP", "CAR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "R"⟩])])])))
    (.ite
      (.call ⟨"COMMON-LISP", "EQUAL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "V"⟩,
          .call ⟨"X86ISA", "X86-ELEM-DEFAULT-TOP"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "K"⟩])]))
      (.var ⟨"ACL2", "R"⟩)
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "CONS"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "K"⟩,
              .var ⟨"ACL2", "V"⟩]),
          .var ⟨"ACL2", "R"⟩])))
    (.ite
      (.call ⟨"COMMON-LISP", "EQUAL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "K"⟩,
          .call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .call ⟨"COMMON-LISP", "CAR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "R"⟩])])]))
      (.ite
        (.call ⟨"COMMON-LISP", "EQUAL"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "V"⟩,
            .call ⟨"X86ISA", "X86-ELEM-DEFAULT-TOP"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "K"⟩])]))
        (.call ⟨"COMMON-LISP", "CDR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "R"⟩]))
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "K"⟩,
                .var ⟨"ACL2", "V"⟩]),
            .call ⟨"COMMON-LISP", "CDR"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "R"⟩])])))
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "R"⟩]),
          .call ⟨"X86ISA", "X86REC-SET1"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "K"⟩,
              .var ⟨"ACL2", "V"⟩,
              .call ⟨"COMMON-LISP", "CDR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "R"⟩])])])))

def fixFormals : List Name := [⟨"ACL2", "X"⟩]
def fixCase : Raw :=
  .call ⟨"ACL2", "BOOL-FIX$INLINE"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])

def observations : List (Object × Object × Object) := [
  (Object.nil, Object.truth, Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]]]], Object.nil, Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]]]], Object.truth, Object.nil),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]]]], Object.nil, Object.nil),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]) (Object.integer (7)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]]]], Object.truth, Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]]]], Object.truth, Object.truth),
  (Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.nil, Object.nil),
  (Object.integer (0), Object.truth, Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]]]], Object.truth, Object.nil),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]]]], Object.nil, Object.truth)]

def inhibitObservations : List (Object × Object) := [
  (Object.nil, Object.nil),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)]], Object.truth),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)]], Object.truth),
  (Object.nil, Object.nil),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.integer (7))]], Object.nil),
  (Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth)]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.truth),
  (Object.integer (0), Object.nil),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]]]], Object.nil)]

end Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders.Source
