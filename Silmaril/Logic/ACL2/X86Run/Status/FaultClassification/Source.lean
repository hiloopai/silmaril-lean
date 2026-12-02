-- Generated from the pinned fault-classification fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.FaultClassification.Source

open Standard Translated

def pageName : Name := ⟨"X86ISA", "PAGE-FAULT-P"⟩
def pageFormals : List Name := [⟨"ACL2", "X"⟩]
def page : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"ACL2", "X"⟩]
    (.ite
      (.call ⟨"ACL2", "TRUE-LISTP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]))
      (.ite
        (.call ⟨"COMMON-LISP", "EQUAL"⟩
          (RawArgs.ofList [
            .call ⟨"ACL2", "LEN"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "X"⟩]),
            .quote (.integer (3))]))
        (.ite
          (.call ⟨"COMMON-LISP", "EQUAL"⟩
            (RawArgs.ofList [
              .call ⟨"COMMON-LISP", "CAR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "X"⟩]),
              .quote (.symbol ⟨"KEYWORD", "PAGE-FAULT"⟩)]))
          (.ite
            (.call ⟨"ACL2", "UNSIGNED-BYTE-P"⟩
              (RawArgs.ofList [
                .quote (.integer (64)),
                .call ⟨"COMMON-LISP", "CAR"⟩
                  (RawArgs.ofList [
                    .call ⟨"COMMON-LISP", "CDR"⟩
                      (RawArgs.ofList [
                        .var ⟨"ACL2", "X"⟩])])]))
            (.call ⟨"ACL2", "SIGNED-BYTE-P"⟩
              (RawArgs.ofList [
                .quote (.integer (48)),
                .call ⟨"COMMON-LISP", "CAR"⟩
                  (RawArgs.ofList [
                    .call ⟨"COMMON-LISP", "CDR"⟩
                      (RawArgs.ofList [
                        .call ⟨"COMMON-LISP", "CDR"⟩
                          (RawArgs.ofList [
                            .var ⟨"ACL2", "X"⟩])])])]))
            (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
          (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "PAGE-FAULT-P"⟩),
      .var ⟨"ACL2", "X"⟩])

def interruptName : Name := ⟨"X86ISA", "GENERAL-INTERRUPT-P"⟩
def interruptFormals : List Name := [⟨"ACL2", "X"⟩]
def interrupt : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"ACL2", "X"⟩]
    (.ite
      (.call ⟨"ACL2", "TRUE-LISTP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]))
      (.ite
        (.call ⟨"COMMON-LISP", "EQUAL"⟩
          (RawArgs.ofList [
            .call ⟨"ACL2", "LEN"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "X"⟩]),
            .quote (.integer (2))]))
        (.ite
          (.call ⟨"COMMON-LISP", "EQUAL"⟩
            (RawArgs.ofList [
              .call ⟨"COMMON-LISP", "CAR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "X"⟩]),
              .quote (.symbol ⟨"KEYWORD", "INTERRUPT"⟩)]))
          (.call ⟨"ACL2", "UNSIGNED-BYTE-P"⟩
            (RawArgs.ofList [
              .quote (.integer (8)),
              .call ⟨"COMMON-LISP", "CAR"⟩
                (RawArgs.ofList [
                  .call ⟨"COMMON-LISP", "CDR"⟩
                    (RawArgs.ofList [
                      .var ⟨"ACL2", "X"⟩])])]))
          (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "GENERAL-INTERRUPT-P"⟩),
      .var ⟨"ACL2", "X"⟩])

def trueListName : Name := ⟨"ACL2", "TRUE-LISTP"⟩
def trueListFormals : List Name := [⟨"ACL2", "X"⟩]
def trueList : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"ACL2", "TRUE-LISTP"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CDR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩])]))
    (.call ⟨"COMMON-LISP", "EQ"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)]))

def lenName : Name := ⟨"ACL2", "LEN"⟩
def lenFormals : List Name := [⟨"ACL2", "X"⟩]
def len : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"ACL2", "BINARY-+"⟩
      (RawArgs.ofList [
        .quote (.integer (1)),
        .call ⟨"ACL2", "LEN"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CDR"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "X"⟩])])]))
    (.quote (.integer (0)))

def unsignedByteName : Name := ⟨"ACL2", "UNSIGNED-BYTE-P"⟩
def unsignedByteFormals : List Name := [⟨"ACL2", "BITS"⟩, ⟨"ACL2", "X"⟩]
def unsignedByte : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "INTEGERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "BITS"⟩]))
    (.ite
      (.call ⟨"COMMON-LISP", "NOT"⟩
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "<"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "BITS"⟩,
              .quote (.integer (0))])]))
      (.call ⟨"ACL2", "INTEGER-RANGE-P"⟩
        (RawArgs.ofList [
          .quote (.integer (0)),
          .call ⟨"COMMON-LISP", "EXPT"⟩
            (RawArgs.ofList [
              .quote (.integer (2)),
              .var ⟨"ACL2", "BITS"⟩]),
          .var ⟨"ACL2", "X"⟩]))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

def signedByteName : Name := ⟨"ACL2", "SIGNED-BYTE-P"⟩
def signedByteFormals : List Name := [⟨"ACL2", "BITS"⟩, ⟨"ACL2", "X"⟩]
def signedByte : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "INTEGERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "BITS"⟩]))
    (.ite
      (.call ⟨"COMMON-LISP", "<"⟩
        (RawArgs.ofList [
          .quote (.integer (0)),
          .var ⟨"ACL2", "BITS"⟩]))
      (.lambda [⟨"ACL2", "Y"⟩, ⟨"ACL2", "X"⟩]
        (.call ⟨"ACL2", "INTEGER-RANGE-P"⟩
          (RawArgs.ofList [
            .call ⟨"ACL2", "UNARY--"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "Y"⟩]),
            .var ⟨"ACL2", "Y"⟩,
            .var ⟨"ACL2", "X"⟩]))
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "EXPT"⟩
            (RawArgs.ofList [
              .quote (.integer (2)),
              .call ⟨"ACL2", "BINARY-+"⟩
                (RawArgs.ofList [
                  .quote (.integer (-1)),
                  .var ⟨"ACL2", "BITS"⟩])]),
          .var ⟨"ACL2", "X"⟩]))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

def integerRangeName : Name := ⟨"ACL2", "INTEGER-RANGE-P"⟩
def integerRangeFormals : List Name := [⟨"ACL2", "LOWER"⟩, ⟨"ACL2", "UPPER"⟩, ⟨"ACL2", "X"⟩]
def integerRange : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "INTEGERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.ite
      (.call ⟨"COMMON-LISP", "NOT"⟩
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "<"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "X"⟩,
              .var ⟨"ACL2", "LOWER"⟩])]))
      (.call ⟨"COMMON-LISP", "<"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .var ⟨"ACL2", "UPPER"⟩]))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

def observations : List (Object × Object × Object) := [
  (Object.nil, Object.nil, Object.nil),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide))], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide))], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide)), Object.integer (0), Object.integer (0), Object.integer (0)], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), Object.integer (0), Object.integer (0)], Object.nil, Object.nil),
  (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide))) (Object.cons (Object.integer (0)) (Object.cons (Object.integer (0)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))))), Object.nil, Object.nil),
  (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide))) (Object.cons (Object.integer (0)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))), Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide)), Object.integer (0), Object.integer (-140737488355328)], Object.truth, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide)), Object.integer (18446744073709551615), Object.integer (140737488355327)], Object.truth, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide)), Object.integer (0), Object.integer (-140737488355329)], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide)), Object.integer (0), Object.integer (140737488355328)], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide)), Object.integer (18446744073709551616), Object.integer (0)], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide)), Object.integer (-1), Object.integer (0)], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide)), Object.rational (Rat.divInt (1) 2), Object.integer (0)], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide)), Object.integer (0), Object.rational (Rat.divInt (1) 2)], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "PAGE-FAULT"⟩).get (by decide)), Object.integer (0), Object.integer (0)], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), Object.integer (0)], Object.nil, Object.truth),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), Object.integer (255)], Object.nil, Object.truth),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), Object.integer (256)], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), Object.integer (-1)], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), Object.rational (Rat.divInt (1) 2)], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), Object.nil], Object.nil, Object.nil),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "INTERRUPT"⟩).get (by decide)), Object.integer (0)], Object.nil, Object.nil)]

end Silmaril.Logic.ACL2.X86Run.Status.FaultClassification.Source
