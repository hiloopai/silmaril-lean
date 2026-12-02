-- Generated from the pinned logical one-byte ModR/M fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm.Source

open Standard Translated

def byteEntries (index : Nat) : List Bool → Literal
  | [] => .symbol ⟨"COMMON-LISP", "NIL"⟩
  | bit :: tail =>
    .cons (.cons (.integer (Int.ofNat index))
      (.symbol ⟨"COMMON-LISP", if bit then "T" else "NIL"⟩)) (byteEntries (index + 1) tail)

def table64 : Literal :=
  .cons (.cons (.symbol ⟨"KEYWORD", "HEADER"⟩) (.cons (.symbol ⟨"KEYWORD", "DIMENSIONS"⟩) (.cons (.cons (.integer (256)) (.symbol ⟨"COMMON-LISP", "NIL"⟩)) (.cons (.symbol ⟨"KEYWORD", "MAXIMUM-LENGTH"⟩) (.cons (.integer (257)) (.cons (.symbol ⟨"KEYWORD", "DEFAULT"⟩) (.cons (.symbol ⟨"ACL2", "X"⟩) (.cons (.symbol ⟨"KEYWORD", "NAME"⟩) (.cons (.symbol ⟨"X86ISA", "64-BIT-MODE-ONE-BYTE-HAS-MODR/M"⟩) (.symbol ⟨"COMMON-LISP", "NIL"⟩)))))))))) (byteEntries 0 [
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, true, false, false, false, false,
    false, true, false, true, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    true, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    true, true, false, false, false, false, true, true,
    false, false, false, false, false, false, false, false,
    true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true,
    false, false, false, false, false, false, true, true])

def table32 : Literal :=
  .cons (.cons (.symbol ⟨"KEYWORD", "HEADER"⟩) (.cons (.symbol ⟨"KEYWORD", "DIMENSIONS"⟩) (.cons (.cons (.integer (256)) (.symbol ⟨"COMMON-LISP", "NIL"⟩)) (.cons (.symbol ⟨"KEYWORD", "MAXIMUM-LENGTH"⟩) (.cons (.integer (257)) (.cons (.symbol ⟨"KEYWORD", "DEFAULT"⟩) (.cons (.symbol ⟨"ACL2", "X"⟩) (.cons (.symbol ⟨"KEYWORD", "NAME"⟩) (.cons (.symbol ⟨"X86ISA", "32-BIT-MODE-ONE-BYTE-HAS-MODR/M"⟩) (.symbol ⟨"COMMON-LISP", "NIL"⟩)))))))))) (byteEntries 0 [
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, true, true, false, false, false, false,
    false, true, false, true, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    true, true, false, false, true, true, true, true,
    false, false, false, false, false, false, false, false,
    true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true,
    false, false, false, false, false, false, true, true])

def queryName : Name := ⟨"X86ISA", "ONE-BYTE-OPCODE-MODR/M-P$INLINE"⟩
def queryFormals : List Name := [⟨"X86ISA", "PROC-MODE"⟩, ⟨"X86ISA", "OPCODE"⟩]
def query : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "PROC-MODE"⟩,
        .quote (.integer (0))]))
    (.call ⟨"X86ISA", "64-BIT-MODE-ONE-BYTE-OPCODE-MODR/M-P$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "OPCODE"⟩]))
    (.call ⟨"X86ISA", "32-BIT-MODE-ONE-BYTE-OPCODE-MODR/M-P$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "OPCODE"⟩]))

def mode64Name : Name := ⟨"X86ISA", "64-BIT-MODE-ONE-BYTE-OPCODE-MODR/M-P$INLINE"⟩
def mode64Formals : List Name := [⟨"X86ISA", "OPCODE"⟩]
def mode64 : Raw :=
  .call ⟨"ACL2", "AREF1"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "64-BIT-MODE-ONE-BYTE-HAS-MODR/M"⟩),
      .quote (table64),
      .var ⟨"X86ISA", "OPCODE"⟩])

def mode32Name : Name := ⟨"X86ISA", "32-BIT-MODE-ONE-BYTE-OPCODE-MODR/M-P$INLINE"⟩
def mode32Formals : List Name := [⟨"X86ISA", "OPCODE"⟩]
def mode32 : Raw :=
  .call ⟨"ACL2", "AREF1"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "32-BIT-MODE-ONE-BYTE-HAS-MODR/M"⟩),
      .quote (table32),
      .var ⟨"X86ISA", "OPCODE"⟩])

def aref1Name : Name := ⟨"ACL2", "AREF1"⟩
def aref1Formals : List Name := [⟨"ACL2", "NAME"⟩, ⟨"ACL2", "L"⟩, ⟨"ACL2", "N"⟩]
def aref1 : Raw :=
  .lambda [⟨"ACL2", "X"⟩, ⟨"ACL2", "L"⟩, ⟨"ACL2", "NAME"⟩]
    (.ite
      (.call ⟨"COMMON-LISP", "NULL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]))
      (.call ⟨"ACL2", "DEFAULT"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "NAME"⟩,
          .var ⟨"ACL2", "L"⟩]))
      (.call ⟨"COMMON-LISP", "CDR"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])))
    (RawArgs.ofList [
      .ite
        (.call ⟨"COMMON-LISP", "NOT"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "EQ"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "N"⟩,
                .quote (.symbol ⟨"KEYWORD", "HEADER"⟩)])]))
        (.call ⟨"ACL2", "ASSOC-EQUAL"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "N"⟩,
            .var ⟨"ACL2", "L"⟩]))
        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)),
      .var ⟨"ACL2", "L"⟩,
      .var ⟨"ACL2", "NAME"⟩])

def defaultName : Name := ⟨"ACL2", "DEFAULT"⟩
def defaultFormals : List Name := [⟨"ACL2", "NAME"⟩, ⟨"ACL2", "L"⟩]
def default : Raw :=
  .call ⟨"COMMON-LISP", "CAR"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CDR"⟩
        (RawArgs.ofList [
          .call ⟨"ACL2", "ASSOC-KEYWORD"⟩
            (RawArgs.ofList [
              .quote (.symbol ⟨"KEYWORD", "DEFAULT"⟩),
              .call ⟨"COMMON-LISP", "CDR"⟩
                (RawArgs.ofList [
                  .call ⟨"ACL2", "HEADER"⟩
                    (RawArgs.ofList [
                      .var ⟨"ACL2", "NAME"⟩,
                      .var ⟨"ACL2", "L"⟩])])])])])

def headerName : Name := ⟨"ACL2", "HEADER"⟩
def headerFormals : List Name := [⟨"ACL2", "NAME"⟩, ⟨"ACL2", "L"⟩]
def header : Raw :=
  .call ⟨"ACL2", "ASSOC-EQUAL"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "HEADER"⟩),
      .var ⟨"ACL2", "L"⟩])

def assocEqualName : Name := ⟨"ACL2", "ASSOC-EQUAL"⟩
def assocEqualFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "ALIST"⟩]
def assocEqual : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "ALIST"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
    (.ite
      (.call ⟨"COMMON-LISP", "EQUAL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .call ⟨"COMMON-LISP", "CAR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "ALIST"⟩])])]))
      (.call ⟨"COMMON-LISP", "CAR"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "ALIST"⟩]))
      (.call ⟨"ACL2", "ASSOC-EQUAL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .call ⟨"COMMON-LISP", "CDR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "ALIST"⟩])])))

def assocKeywordName : Name := ⟨"ACL2", "ASSOC-KEYWORD"⟩
def assocKeywordFormals : List Name := [⟨"ACL2", "KEY"⟩, ⟨"ACL2", "L"⟩]
def assocKeyword : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "L"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
    (.ite
      (.call ⟨"COMMON-LISP", "EQ"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "KEY"⟩,
          .call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "L"⟩])]))
      (.var ⟨"ACL2", "L"⟩)
      (.call ⟨"ACL2", "ASSOC-KEYWORD"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "KEY"⟩,
          .call ⟨"COMMON-LISP", "CDR"⟩
            (RawArgs.ofList [
              .call ⟨"COMMON-LISP", "CDR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "L"⟩])])])))

def eqName : Name := ⟨"COMMON-LISP", "EQ"⟩
def eqFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def eq : Raw :=
  .call ⟨"COMMON-LISP", "EQUAL"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩,
      .var ⟨"ACL2", "Y"⟩])

def nullName : Name := ⟨"COMMON-LISP", "NULL"⟩
def nullFormals : List Name := [⟨"ACL2", "X"⟩]
def null : Raw :=
  .call ⟨"COMMON-LISP", "EQ"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩,
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])

def notName : Name := ⟨"COMMON-LISP", "NOT"⟩
def notFormals : List Name := [⟨"ACL2", "P"⟩]
def not : Raw :=
  .ite
    (.var ⟨"ACL2", "P"⟩)
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
    (.quote (.symbol ⟨"COMMON-LISP", "T"⟩))

def endpName : Name := ⟨"COMMON-LISP", "ENDP"⟩
def endpFormals : List Name := [⟨"ACL2", "X"⟩]
def endp : Raw :=
  .call ⟨"COMMON-LISP", "ATOM"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])

def atomName : Name := ⟨"COMMON-LISP", "ATOM"⟩
def atomFormals : List Name := [⟨"ACL2", "X"⟩]
def atom : Raw :=
  .call ⟨"COMMON-LISP", "NOT"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CONSP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def observations : List (Object × Object × Object) := [
  (Object.integer (0), Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (0), Object.integer (256), Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (0), Object.integer (257), Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HEADER"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (0), Object.nil, Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (0), Object.truth, Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (0), Object.rational (Rat.divInt (1) 2), Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (0), Object.ofParts (Rat.ofInt (1)) (Rat.ofInt (1)), Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (0), Object.character 65, Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (0), Object.string [98, 121, 116, 101], Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (0), Object.cons (Object.integer (1)) (Object.integer (2)), Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (1), Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (1), Object.integer (256), Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HEADER"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (1), Object.nil, Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (1), Object.rational (Rat.divInt (1) 2), Object.symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))),
  (Object.integer (0), Object.integer (98), Object.nil),
  (Object.integer (1), Object.integer (98), Object.truth),
  (Object.integer (2), Object.integer (98), Object.truth),
  (Object.integer (-1), Object.integer (98), Object.truth),
  (Object.rational (Rat.divInt (1) 2), Object.integer (98), Object.truth),
  (Object.nil, Object.integer (98), Object.truth),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (98), Object.truth),
  (Object.cons (Object.integer (0)) (Object.integer (0)), Object.integer (98), Object.truth),
  (Object.ofParts (Rat.ofInt (0)) (Rat.ofInt (1)), Object.integer (98), Object.truth),
  (Object.string [48], Object.integer (98), Object.truth)]

def arrayObservations : List (Object × Object × Object) := [
  (Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HEADER"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "DIMENSIONS"⟩).get (by decide)), Object.ofList [Object.integer (1)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "DEFAULT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISSING"⟩).get (by decide))], Object.cons (Object.integer (0)) (Object.truth), Object.cons (Object.integer (0)) (Object.integer (3))], Object.integer (0), Object.truth),
  (Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HEADER"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "DIMENSIONS"⟩).get (by decide)), Object.ofList [Object.integer (1)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "DEFAULT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISSING"⟩).get (by decide))], Object.ofList [Object.integer (0)]], Object.integer (0), Object.nil),
  (Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HEADER"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "DIMENSIONS"⟩).get (by decide)), Object.ofList [Object.integer (1)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "DEFAULT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISSING"⟩).get (by decide))], Object.cons (Object.integer (0)) (Object.truth)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HEADER"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISSING"⟩).get (by decide))),
  (Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HEADER"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "DIMENSIONS"⟩).get (by decide)), Object.ofList [Object.integer (1)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "DEFAULT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISSING"⟩).get (by decide))], Object.cons (Object.integer (0)) (Object.truth)], Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISSING"⟩).get (by decide))),
  (Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HEADER"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "DEFAULT"⟩).get (by decide)), Object.integer (0)], Object.cons (Object.rational (Rat.divInt (1) 2)) (Object.truth), Object.cons (Object.integer (-1)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEGATIVE"⟩).get (by decide)))], Object.rational (Rat.divInt (1) 2), Object.truth),
  (Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HEADER"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "DEFAULT"⟩).get (by decide)), Object.integer (0)], Object.cons (Object.rational (Rat.divInt (1) 2)) (Object.truth), Object.cons (Object.integer (-1)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEGATIVE"⟩).get (by decide)))], Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEGATIVE"⟩).get (by decide))),
  (Object.cons (Object.cons (Object.integer (2)) (Object.truth)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))), Object.integer (1), Object.nil),
  (Object.cons (Object.cons (Object.integer (2)) (Object.truth)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))), Object.integer (2), Object.truth),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-ELEMENT"⟩).get (by decide)), Object.cons (Object.nil) (Object.truth)], Object.nil, Object.nil),
  (Object.ofList [Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HEADER"⟩).get (by decide))) (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "DEFAULT"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))))], Object.integer (0), Object.nil),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0), Object.nil)]

end Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm.Source
