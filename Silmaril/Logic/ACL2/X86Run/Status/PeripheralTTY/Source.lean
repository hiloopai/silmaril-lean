-- Generated from the pinned logical TTY fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Source

open Standard Translated

def readName : Name := ⟨"X86ISA", "READ-TTY"⟩
def readFormals : List Name := [⟨"X86ISA", "X86"⟩]
def read : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "X86"⟩]
    (.lambda [⟨"X86ISA", "BUF"⟩, ⟨"X86ISA", "X86"⟩]
      (.ite
        (.call ⟨"COMMON-LISP", "NULL"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "BUF"⟩]))
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "X86"⟩,
                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
        (.lambda [⟨"X86ISA", "BYT"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BUF"⟩]
          (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BYT"⟩]
            (.call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "BYT"⟩,
                .call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "X86"⟩,
                    .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
            (RawArgs.ofList [
              .call ⟨"X86ISA", "!TTY-IN"⟩
                (RawArgs.ofList [
                  .call ⟨"COMMON-LISP", "CDR"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "BUF"⟩]),
                  .var ⟨"X86ISA", "X86"⟩]),
              .var ⟨"X86ISA", "BYT"⟩]))
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CAR"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "BUF"⟩]),
            .var ⟨"X86ISA", "X86"⟩,
            .var ⟨"X86ISA", "BUF"⟩])))
      (RawArgs.ofList [
        .call ⟨"X86ISA", "TTY-IN"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "X86"⟩]),
        .var ⟨"X86ISA", "X86"⟩]))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "READ-TTY"⟩),
      .var ⟨"X86ISA", "X86"⟩])

def writeName : Name := ⟨"X86ISA", "WRITE-TTY"⟩
def writeFormals : List Name := [⟨"ACL2", "C"⟩, ⟨"X86ISA", "X86"⟩]
def write : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "C"⟩]
    (.call ⟨"X86ISA", "!TTY-OUT"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "C"⟩,
            .call ⟨"X86ISA", "TTY-OUT"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "X86"⟩])]),
        .var ⟨"X86ISA", "X86"⟩]))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "WRITE-TTY"⟩),
      .var ⟨"X86ISA", "X86"⟩,
      .var ⟨"ACL2", "C"⟩])

def bufferFixName : Name := ⟨"X86ISA", "TTY-BUFFER-FIX"⟩
def bufferFixFormals : List Name := [⟨"ACL2", "X"⟩]
def bufferFix : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"ACL2", "X"⟩]
    (.ite
      (.call ⟨"X86ISA", "TTY-BUFFERP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]))
      (.var ⟨"ACL2", "X"⟩)
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "TTY-BUFFER-FIX"⟩),
      .var ⟨"ACL2", "X"⟩])

def inputName : Name := ⟨"X86ISA", "TTY-IN"⟩
def inputFormals : List Name := [⟨"X86ISA", "X86"⟩]
def input : Raw :=
  .call ⟨"X86ISA", "TTY-IN$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def inputAName : Name := ⟨"X86ISA", "TTY-IN$A"⟩
def inputAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def inputA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "TTY-IN"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def setInputName : Name := ⟨"X86ISA", "!TTY-IN"⟩
def setInputFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86"⟩]
def setInput : Raw :=
  .call ⟨"X86ISA", "!TTY-IN$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def setInputAName : Name := ⟨"X86ISA", "!TTY-IN$A"⟩
def setInputAFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86$A"⟩]
def setInputA : Raw :=
  .call ⟨"X86ISA", "XW"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "TTY-IN"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def outputName : Name := ⟨"X86ISA", "TTY-OUT"⟩
def outputFormals : List Name := [⟨"X86ISA", "X86"⟩]
def output : Raw :=
  .call ⟨"X86ISA", "TTY-OUT$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def outputAName : Name := ⟨"X86ISA", "TTY-OUT$A"⟩
def outputAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def outputA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "TTY-OUT"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def setOutputName : Name := ⟨"X86ISA", "!TTY-OUT"⟩
def setOutputFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86"⟩]
def setOutput : Raw :=
  .call ⟨"X86ISA", "!TTY-OUT$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def setOutputAName : Name := ⟨"X86ISA", "!TTY-OUT$A"⟩
def setOutputAFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86$A"⟩]
def setOutputA : Raw :=
  .call ⟨"X86ISA", "XW"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "TTY-OUT"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def inputFixFormals : List Name := [⟨"ACL2", "X"⟩]
def inputFix : Raw :=
  .call ⟨"X86ISA", "TTY-BUFFER-FIX"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])

def outputFixFormals : List Name := [⟨"ACL2", "X"⟩]
def outputFix : Raw :=
  .call ⟨"X86ISA", "TTY-BUFFER-FIX"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])

def fixObservations : List (Object × Object) := [
  (Object.nil, Object.nil),
  (Object.ofList [Object.integer (0), Object.integer (255)], Object.ofList [Object.integer (0), Object.integer (255)]),
  (Object.cons (Object.integer (1)) (Object.integer (2)), Object.nil),
  (Object.ofList [Object.integer (256)], Object.nil),
  (Object.ofList [Object.integer (-1)], Object.nil),
  (Object.ofList [Object.rational (Rat.divInt (1) 2)], Object.nil),
  (Object.ofList [Object.nil], Object.nil),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.nil)]

def readObservations : List (Object × Object) := [
  (Object.nil, Object.ofList [Object.nil, Object.nil]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.ofList [Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))]),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]], Object.ofList [Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (255)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]]]),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (256)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]], Object.ofList [Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (256)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]]]),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0)], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))]) (Object.cons (Object.integer (3)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))))]], Object.ofList [Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0)], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))]) (Object.cons (Object.integer (3)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))))]]]),
  (Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (7)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (8)]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.ofList [Object.integer (7), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (8)]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))]),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]], Object.ofList [Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]]]),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (255)]]], Object.ofList [Object.integer (255), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9))]]])]

def writeObservations : List (Object × Object × Object) := [
  (Object.integer (255), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (255), Object.integer (3)]]]),
  (Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (0), Object.integer (3)]]]),
  (Object.integer (-1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)]]]),
  (Object.integer (256), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)]]]),
  (Object.rational (Rat.divInt (3) 2), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)]]]),
  (Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)]]]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0), Object.integer (255)]]]),
  (Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (256)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (0)]], Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (256)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]]),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0)], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))]) (Object.cons (Object.integer (3)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (1)]], Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (0)], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))]) (Object.cons (Object.integer (3)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))))]]),
  (Object.integer (2), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (7)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (8)]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-IN"⟩).get (by decide))], Object.integer (7)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (2), Object.integer (8)]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))),
  (Object.integer (3), Object.nil, Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (3)]]]),
  (Object.integer (4), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TTY-OUT"⟩).get (by decide))], Object.integer (4)]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))))]

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Source
