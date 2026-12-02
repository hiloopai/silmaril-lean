-- Generated from the pinned logical peripheral counter fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Source

open Standard Translated

def readName : Name := ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩
def readFormals : List Name := [⟨"X86ISA", "X86"⟩]
def read : Raw :=
  .call ⟨"X86ISA", "TIME-STAMP-COUNTER$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def readAName : Name := ⟨"X86ISA", "TIME-STAMP-COUNTER$A"⟩
def readAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def readA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def writeName : Name := ⟨"X86ISA", "!TIME-STAMP-COUNTER"⟩
def writeFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86"⟩]
def write : Raw :=
  .call ⟨"X86ISA", "!TIME-STAMP-COUNTER$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def writeAName : Name := ⟨"X86ISA", "!TIME-STAMP-COUNTER$A"⟩
def writeAFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86$A"⟩]
def writeA : Raw :=
  .call ⟨"X86ISA", "XW"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def narrowName : Name := ⟨"X86ISA", "N64$INLINE"⟩
def narrowFormals : List Name := [⟨"ACL2", "X"⟩]
def narrow : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (64)),
      .var ⟨"ACL2", "X"⟩])

def nfixName : Name := ⟨"ACL2", "NFIX"⟩
def nfixFormals : List Name := [⟨"ACL2", "X"⟩]
def nfix : Raw :=
  .ite
    (.ite
      (.call ⟨"COMMON-LISP", "INTEGERP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]))
      (.call ⟨"COMMON-LISP", "NOT"⟩
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "<"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "X"⟩,
              .quote (.integer (0))])]))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (.var ⟨"ACL2", "X"⟩)
    (.quote (.integer (0)))

def advanceFormals : List Name := [⟨"X86ISA", "X86"⟩]
def advance : Raw :=
  .lambda [⟨"X86ISA", "TIME-STAMP-COUNTER"⟩, ⟨"X86ISA", "X86"⟩]
    (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩]
      (.var ⟨"X86ISA", "X86"⟩)
      (RawArgs.ofList [
        .call ⟨"X86ISA", "!TIME-STAMP-COUNTER"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩,
            .var ⟨"X86ISA", "X86"⟩]),
        .var ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "N64$INLINE"⟩
        (RawArgs.ofList [
          .call ⟨"ACL2", "BINARY-+"⟩
            (RawArgs.ofList [
              .quote (.integer (1)),
              .call ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "X86"⟩])])]),
      .var ⟨"X86ISA", "X86"⟩])

def fixFormals : List Name := [⟨"ACL2", "X"⟩]
def fixCase : Raw := .call ⟨"ACL2", "NFIX"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])

def phaseObservations : List (Object × Object × Object) := [
  (Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)))),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (7))]], Object.integer (7), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (8))]]),
  (Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (7))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNPARSED-TAIL"⟩).get (by decide))), Object.integer (7), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (8))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNPARSED-TAIL"⟩).get (by decide)))),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (-2))]], Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))], Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (-2))]]),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.rational (Rat.divInt (3) 2))]], Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))], Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.rational (Rat.divInt (3) 2))]]),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (18446744073709551615))]], Object.integer (18446744073709551615), Object.nil),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (18446744073709551616))]], Object.integer (18446744073709551616), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (18446744073709551623))]], Object.integer (18446744073709551623), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (8))]]),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (0))]], Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))], Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (0))]]),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (7)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (8))]], Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))], Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (7)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (8))]])]

def writeObservations : List (Object × Object × Object) := [
  (Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (7))]], Object.nil),
  (Object.integer (-1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (7))]], Object.nil),
  (Object.rational (Rat.divInt (3) 2), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (7))]], Object.nil),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (7))]], Object.nil),
  (Object.ofParts (Rat.ofInt (1)) (Rat.ofInt (2)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (7))]], Object.nil),
  (Object.integer (18446744073709551616), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (18446744073709551616))]]),
  (Object.integer (9), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (7))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNPARSED-TAIL"⟩).get (by decide))), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNPARSED-TAIL"⟩).get (by decide)))),
  (Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (-2))]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (-2))]]),
  (Object.integer (9), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (-2))]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (9))], Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (-2))]]),
  (Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)))]

def widthObservations : List (Object × Object) := [
  (Object.integer (-1), Object.integer (18446744073709551615)),
  (Object.integer (0), Object.integer (0)),
  (Object.integer (18446744073709551615), Object.integer (18446744073709551615)),
  (Object.integer (18446744073709551616), Object.integer (0)),
  (Object.integer (18446744073709551617), Object.integer (1)),
  (Object.rational (Rat.divInt (3) 2), Object.integer (0)),
  (Object.ofParts (Rat.ofInt (1)) (Rat.ofInt (2)), Object.integer (0)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0)),
  (Object.cons (Object.integer (1)) (Object.integer (2)), Object.integer (0))]

end Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Source
