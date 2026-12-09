-- Generated from the pinned logical ADD-TO-*IP fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Source

open Standard Translated

def addName : Name := ⟨"X86ISA", "ADD-TO-*IP$INLINE"⟩
def addFormals : List Name := [⟨"X86ISA", "PROC-MODE"⟩, ⟨"X86ISA", "*IP"⟩, ⟨"X86ISA", "DELTA"⟩, ⟨"X86ISA", "X86"⟩]
def add : Raw :=
  .lambda [⟨"X86ISA", "*IP+DELTA"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "PROC-MODE"⟩]
    (.ite
      (.call ⟨"COMMON-LISP", "EQL"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "PROC-MODE"⟩,
          .quote (.integer (0))]))
      (.ite
        (.call ⟨"X86ISA", "CANONICAL-ADDRESS-P$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "*IP+DELTA"⟩]))
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "*IP+DELTA"⟩,
                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .quote (.symbol ⟨"KEYWORD", "NON-CANONICAL-INSTRUCTION-POINTER"⟩),
                .call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "*IP+DELTA"⟩,
                    .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]),
            .quote (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩))])))
      (.ite
        (.call ⟨"COMMON-LISP", "EQL"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "PROC-MODE"⟩,
            .quote (.integer (1))]))
        (.lambda [⟨"X86ISA", "CS.LIMIT"⟩, ⟨"X86ISA", "*IP+DELTA"⟩]
          (.ite
            (.ite
              (.call ⟨"COMMON-LISP", "NOT"⟩
                (RawArgs.ofList [
                  .call ⟨"COMMON-LISP", "<"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "*IP+DELTA"⟩,
                      .quote (.integer (0))])]))
              (.call ⟨"COMMON-LISP", "NOT"⟩
                (RawArgs.ofList [
                  .call ⟨"COMMON-LISP", "<"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "CS.LIMIT"⟩,
                      .var ⟨"X86ISA", "*IP+DELTA"⟩])]))
              (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
            (.call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
                .call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "*IP+DELTA"⟩,
                    .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
            (.call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .quote (.symbol ⟨"KEYWORD", "OUT-OF-SEGMENT-INSTRUCTION-POINTER"⟩),
                    .call ⟨"COMMON-LISP", "CONS"⟩
                      (RawArgs.ofList [
                        .var ⟨"X86ISA", "CS.LIMIT"⟩,
                        .call ⟨"COMMON-LISP", "CONS"⟩
                          (RawArgs.ofList [
                            .var ⟨"X86ISA", "*IP+DELTA"⟩,
                            .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]),
                .quote (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩))])))
          (RawArgs.ofList [
            .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
              (RawArgs.ofList [
                .quote (.integer (32)),
                .call ⟨"X86ISA", "SEG-HIDDEN-LIMITI"⟩
                  (RawArgs.ofList [
                    .quote (.integer (1)),
                    .var ⟨"X86ISA", "X86"⟩])]),
            .var ⟨"X86ISA", "*IP+DELTA"⟩]))
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .quote (.symbol ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩),
                .call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "PROC-MODE"⟩,
                    .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]),
            .quote (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩))]))))
    (RawArgs.ofList [
      .call ⟨"ACL2", "BINARY-+"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "*IP"⟩,
          .var ⟨"X86ISA", "DELTA"⟩]),
      .var ⟨"X86ISA", "X86"⟩,
      .var ⟨"X86ISA", "PROC-MODE"⟩])

def canonicalName : Name := ⟨"X86ISA", "CANONICAL-ADDRESS-P$INLINE"⟩
def canonicalFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩]
def canonical : Raw :=
  .call ⟨"ACL2", "SIGNED-BYTE-P"⟩
    (RawArgs.ofList [
      .quote (.integer (48)),
      .var ⟨"X86ISA", "LIN-ADDR"⟩])

def segmentLimitName : Name := ⟨"X86ISA", "SEG-HIDDEN-LIMITI"⟩
def segmentLimitFormals : List Name := [⟨"ACL2", "I"⟩, ⟨"X86ISA", "X86"⟩]
def segmentLimit : Raw :=
  .call ⟨"X86ISA", "SEG-HIDDEN-LIMITI$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "I"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def segmentLimitAName : Name := ⟨"X86ISA", "SEG-HIDDEN-LIMITI$A"⟩
def segmentLimitAFormals : List Name := [⟨"RSTOBJ2", "IDX"⟩, ⟨"X86ISA", "X86$A"⟩]
def segmentLimitA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩),
      .var ⟨"RSTOBJ2", "IDX"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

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

def exptName : Name := ⟨"COMMON-LISP", "EXPT"⟩
def exptFormals : List Name := [⟨"ACL2", "R"⟩, ⟨"ACL2", "I"⟩]
def expt : Raw :=
  .ite
    (.call ⟨"ACL2", "ZIP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "I"⟩]))
    (.quote (.integer (1)))
    (.ite
      (.call ⟨"COMMON-LISP", "="⟩
        (RawArgs.ofList [
          .call ⟨"ACL2", "FIX"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "R"⟩]),
          .quote (.integer (0))]))
      (.quote (.integer (0)))
      (.ite
        (.call ⟨"COMMON-LISP", "<"⟩
          (RawArgs.ofList [
            .quote (.integer (0)),
            .var ⟨"ACL2", "I"⟩]))
        (.call ⟨"ACL2", "BINARY-*"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "R"⟩,
            .call ⟨"COMMON-LISP", "EXPT"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "R"⟩,
                .call ⟨"ACL2", "BINARY-+"⟩
                  (RawArgs.ofList [
                    .var ⟨"ACL2", "I"⟩,
                    .quote (.integer (-1))])])]))
        (.call ⟨"ACL2", "BINARY-*"⟩
          (RawArgs.ofList [
            .call ⟨"ACL2", "UNARY-/"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "R"⟩]),
            .call ⟨"COMMON-LISP", "EXPT"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "R"⟩,
                .call ⟨"ACL2", "BINARY-+"⟩
                  (RawArgs.ofList [
                    .var ⟨"ACL2", "I"⟩,
                    .quote (.integer (1))])])]))))

def zipName : Name := ⟨"ACL2", "ZIP"⟩
def zipFormals : List Name := [⟨"ACL2", "X"⟩]
def zip : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "INTEGERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"COMMON-LISP", "="⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (0))]))
    (.quote (.symbol ⟨"COMMON-LISP", "T"⟩))

def fixName : Name := ⟨"ACL2", "FIX"⟩
def fixFormals : List Name := [⟨"ACL2", "X"⟩]
def fix : Raw :=
  .ite
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.var ⟨"ACL2", "X"⟩)
    (.quote (.integer (0)))

def observations : List (Object × Object × Object × Object × Object × Object) := [
  (Object.integer (0), Object.integer (-140737488355328), Object.integer (0), Object.nil, Object.integer (0), Object.ofList [Object.nil, Object.integer (-140737488355328)]),
  (Object.integer (0), Object.integer (140737488355327), Object.integer (0), Object.nil, Object.integer (0), Object.ofList [Object.nil, Object.integer (140737488355327)]),
  (Object.integer (0), Object.integer (-140737488355328), Object.integer (-1), Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-INSTRUCTION-POINTER"⟩).get (by decide)), Object.integer (-140737488355329)], Object.integer (0)]),
  (Object.integer (0), Object.integer (140737488355327), Object.integer (1), Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-INSTRUCTION-POINTER"⟩).get (by decide)), Object.integer (140737488355328)], Object.integer (0)]),
  (Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (7), Object.nil, Object.integer (0), Object.ofList [Object.nil, Object.integer (7)]),
  (Object.integer (0), Object.rational (Rat.divInt (1) 2), Object.rational (Rat.divInt (1) 2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0), Object.ofList [Object.nil, Object.integer (1)]),
  (Object.integer (0), Object.rational (Rat.divInt (1) 2), Object.integer (0), Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-INSTRUCTION-POINTER"⟩).get (by decide)), Object.rational (Rat.divInt (1) 2)], Object.integer (0)]),
  (Object.integer (0), Object.ofParts (Rat.ofInt (1)) (Rat.ofInt (1)), Object.ofParts (Rat.ofInt (2)) (Rat.ofInt (-1)), Object.nil, Object.integer (0), Object.ofList [Object.nil, Object.integer (3)]),
  (Object.integer (0), Object.ofParts (Rat.ofInt (1)) (Rat.ofInt (1)), Object.integer (0), Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-INSTRUCTION-POINTER"⟩).get (by decide)), Object.ofParts (Rat.ofInt (1)) (Rat.ofInt (1))], Object.integer (0)]),
  (Object.integer (1), Object.integer (0), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]], Object.integer (16), Object.ofList [Object.nil, Object.integer (0)]),
  (Object.integer (1), Object.integer (15), Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]], Object.integer (16), Object.ofList [Object.nil, Object.integer (16)]),
  (Object.integer (1), Object.integer (16), Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]], Object.integer (16), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OUT-OF-SEGMENT-INSTRUCTION-POINTER"⟩).get (by decide)), Object.integer (16), Object.integer (17)], Object.integer (0)]),
  (Object.integer (1), Object.integer (0), Object.integer (-1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]], Object.integer (16), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OUT-OF-SEGMENT-INSTRUCTION-POINTER"⟩).get (by decide)), Object.integer (16), Object.integer (-1)], Object.integer (0)]),
  (Object.integer (1), Object.rational (Rat.divInt (1) 2), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]], Object.integer (16), Object.ofList [Object.nil, Object.rational (Rat.divInt (1) 2)]),
  (Object.integer (1), Object.ofParts (Rat.ofInt (4)) (Rat.ofInt (1)), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]], Object.integer (16), Object.ofList [Object.nil, Object.ofParts (Rat.ofInt (4)) (Rat.ofInt (1))]),
  (Object.integer (1), Object.ofParts (Rat.ofInt (16)) (Rat.ofInt (1)), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]], Object.integer (16), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OUT-OF-SEGMENT-INSTRUCTION-POINTER"⟩).get (by decide)), Object.integer (16), Object.ofParts (Rat.ofInt (16)) (Rat.ofInt (1))], Object.integer (0)]),
  (Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]], Object.integer (16), Object.ofList [Object.nil, Object.integer (1)]),
  (Object.integer (1), Object.integer (4294967295), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (4294967295))]], Object.integer (4294967295), Object.ofList [Object.nil, Object.integer (4294967295)]),
  (Object.integer (1), Object.integer (4294967295), Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (4294967295))]], Object.integer (4294967295), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OUT-OF-SEGMENT-INSTRUCTION-POINTER"⟩).get (by decide)), Object.integer (4294967295), Object.integer (4294967296)], Object.integer (0)]),
  (Object.integer (1), Object.integer (16), Object.integer (0), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))), Object.integer (16), Object.ofList [Object.nil, Object.integer (16)]),
  (Object.integer (1), Object.integer (1), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))], Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]], Object.integer (0), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OUT-OF-SEGMENT-INSTRUCTION-POINTER"⟩).get (by decide)), Object.integer (0), Object.integer (1)], Object.integer (0)]),
  (Object.integer (1), Object.integer (1), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (4294967312))]], Object.integer (0), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OUT-OF-SEGMENT-INSTRUCTION-POINTER"⟩).get (by decide)), Object.integer (0), Object.integer (1)], Object.integer (0)]),
  (Object.integer (1), Object.integer (1), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.rational (Rat.divInt (1) 2))]], Object.integer (0), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OUT-OF-SEGMENT-INSTRUCTION-POINTER"⟩).get (by decide)), Object.integer (0), Object.integer (1)], Object.integer (0)]),
  (Object.integer (1), Object.integer (1), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (16))]], Object.integer (0), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OUT-OF-SEGMENT-INSTRUCTION-POINTER"⟩).get (by decide)), Object.integer (0), Object.integer (1)], Object.integer (0)]),
  (Object.integer (1), Object.integer (0), Object.integer (0), Object.nil, Object.integer (0), Object.ofList [Object.nil, Object.integer (0)]),
  (Object.integer (1), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OUT-OF-SEGMENT-INSTRUCTION-POINTER"⟩).get (by decide)), Object.integer (0), Object.integer (1)], Object.integer (0)]),
  (Object.integer (2), Object.integer (-140737488355328), Object.integer (10), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]], Object.integer (16), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩).get (by decide)), Object.integer (2)], Object.integer (0)]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (9), Object.integer (7), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (16))]], Object.integer (16), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))], Object.integer (0)]),
  (Object.rational (Rat.divInt (1) 2), Object.integer (0), Object.integer (0), Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩).get (by decide)), Object.rational (Rat.divInt (1) 2)], Object.integer (0)]),
  (Object.nil, Object.integer (0), Object.integer (0), Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩).get (by decide)), Object.nil], Object.integer (0)])]

def canonicalObservations : List (Object × Object) := [
  (Object.integer (-140737488355329), Object.nil),
  (Object.integer (-140737488355328), Object.truth),
  (Object.integer (140737488355327), Object.truth),
  (Object.integer (140737488355328), Object.nil),
  (Object.rational (Rat.divInt (1) 2), Object.nil),
  (Object.ofParts (Rat.ofInt (1)) (Rat.ofInt (1)), Object.nil),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.nil),
  (Object.cons (Object.integer (1)) (Object.integer (2)), Object.nil)]

end Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Source
