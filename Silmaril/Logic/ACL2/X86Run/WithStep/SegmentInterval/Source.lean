-- Generated from the pinned compatibility-mode address fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Source

open Standard Translated

def continuationFormals : List Name := [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "EFF-ADDR"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "NBYTES"⟩]
def continuation : Raw :=
  .lambda [⟨"ACL2", "(THE (UNSIGNED-BYTE 32) BASE)"⟩, ⟨"ACL2", "(THE (UNSIGNED-BYTE 33) LOWER-BOUND)"⟩, ⟨"ACL2", "(THE (UNSIGNED-BYTE 32) UPPER-BOUND)"⟩, ⟨"X86ISA", "EFF-ADDR"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "NBYTES"⟩]
    (.lambda [⟨"X86ISA", "BASE"⟩, ⟨"ACL2", "(THE (UNSIGNED-BYTE 32) UPPER-BOUND)"⟩, ⟨"X86ISA", "NBYTES"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "EFF-ADDR"⟩, ⟨"ACL2", "(THE (UNSIGNED-BYTE 33) LOWER-BOUND)"⟩]
      (.lambda [⟨"X86ISA", "LOWER-BOUND"⟩, ⟨"X86ISA", "EFF-ADDR"⟩, ⟨"X86ISA", "BASE"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "NBYTES"⟩, ⟨"ACL2", "(THE (UNSIGNED-BYTE 32) UPPER-BOUND)"⟩]
        (.lambda [⟨"X86ISA", "UPPER-BOUND"⟩, ⟨"X86ISA", "NBYTES"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "BASE"⟩, ⟨"X86ISA", "LOWER-BOUND"⟩, ⟨"X86ISA", "EFF-ADDR"⟩]
          (.lambda [⟨"X86ISA", "FIRST-ADDR"⟩, ⟨"X86ISA", "LOWER-BOUND"⟩, ⟨"X86ISA", "UPPER-BOUND"⟩, ⟨"X86ISA", "BASE"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "NBYTES"⟩, ⟨"X86ISA", "EFF-ADDR"⟩]
            (.lambda [⟨"X86ISA", "LAST-ADDR"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "EFF-ADDR"⟩, ⟨"X86ISA", "BASE"⟩, ⟨"X86ISA", "UPPER-BOUND"⟩, ⟨"X86ISA", "LOWER-BOUND"⟩, ⟨"X86ISA", "FIRST-ADDR"⟩]
              (.ite
                (.ite
                  (.call ⟨"COMMON-LISP", "NOT"⟩
                    (RawArgs.ofList [
                      .call ⟨"COMMON-LISP", "<"⟩
                        (RawArgs.ofList [
                          .var ⟨"X86ISA", "FIRST-ADDR"⟩,
                          .var ⟨"X86ISA", "LOWER-BOUND"⟩])]))
                  (.call ⟨"COMMON-LISP", "NOT"⟩
                    (RawArgs.ofList [
                      .call ⟨"COMMON-LISP", "<"⟩
                        (RawArgs.ofList [
                          .var ⟨"X86ISA", "UPPER-BOUND"⟩,
                          .var ⟨"X86ISA", "LAST-ADDR"⟩])]))
                  (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
                (.lambda [⟨"X86ISA", "LIN-ADDR"⟩]
                  (.call ⟨"COMMON-LISP", "CONS"⟩
                    (RawArgs.ofList [
                      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
                      .call ⟨"COMMON-LISP", "CONS"⟩
                        (RawArgs.ofList [
                          .var ⟨"X86ISA", "LIN-ADDR"⟩,
                          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
                  (RawArgs.ofList [
                    .call ⟨"X86ISA", "N32$INLINE"⟩
                      (RawArgs.ofList [
                        .call ⟨"ACL2", "BINARY-+"⟩
                          (RawArgs.ofList [
                            .var ⟨"X86ISA", "BASE"⟩,
                            .var ⟨"X86ISA", "EFF-ADDR"⟩])])]))
                (.call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .call ⟨"COMMON-LISP", "CONS"⟩
                      (RawArgs.ofList [
                        .quote (.symbol ⟨"KEYWORD", "SEGMENT-LIMIT-FAIL"⟩),
                        .call ⟨"COMMON-LISP", "CONS"⟩
                          (RawArgs.ofList [
                            .call ⟨"COMMON-LISP", "CONS"⟩
                              (RawArgs.ofList [
                                .var ⟨"X86ISA", "SEG-REG"⟩,
                                .call ⟨"COMMON-LISP", "CONS"⟩
                                  (RawArgs.ofList [
                                    .var ⟨"X86ISA", "EFF-ADDR"⟩,
                                    .call ⟨"COMMON-LISP", "CONS"⟩
                                      (RawArgs.ofList [
                                        .var ⟨"X86ISA", "LOWER-BOUND"⟩,
                                        .call ⟨"COMMON-LISP", "CONS"⟩
                                          (RawArgs.ofList [
                                            .var ⟨"X86ISA", "UPPER-BOUND"⟩,
                                            .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])])]),
                            .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]),
                    .quote (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩))])))
              (RawArgs.ofList [
                .call ⟨"ACL2", "BINARY-+"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "EFF-ADDR"⟩,
                    .call ⟨"ACL2", "BINARY-+"⟩
                      (RawArgs.ofList [
                        .var ⟨"X86ISA", "NBYTES"⟩,
                        .quote (.integer (-1))])]),
                .var ⟨"X86ISA", "SEG-REG"⟩,
                .var ⟨"X86ISA", "EFF-ADDR"⟩,
                .var ⟨"X86ISA", "BASE"⟩,
                .var ⟨"X86ISA", "UPPER-BOUND"⟩,
                .var ⟨"X86ISA", "LOWER-BOUND"⟩,
                .var ⟨"X86ISA", "FIRST-ADDR"⟩]))
            (RawArgs.ofList [
              .var ⟨"X86ISA", "EFF-ADDR"⟩,
              .var ⟨"X86ISA", "LOWER-BOUND"⟩,
              .var ⟨"X86ISA", "UPPER-BOUND"⟩,
              .var ⟨"X86ISA", "BASE"⟩,
              .var ⟨"X86ISA", "SEG-REG"⟩,
              .var ⟨"X86ISA", "NBYTES"⟩,
              .var ⟨"X86ISA", "EFF-ADDR"⟩]))
          (RawArgs.ofList [
            .var ⟨"ACL2", "(THE (UNSIGNED-BYTE 32) UPPER-BOUND)"⟩,
            .var ⟨"X86ISA", "NBYTES"⟩,
            .var ⟨"X86ISA", "SEG-REG"⟩,
            .var ⟨"X86ISA", "BASE"⟩,
            .var ⟨"X86ISA", "LOWER-BOUND"⟩,
            .var ⟨"X86ISA", "EFF-ADDR"⟩]))
        (RawArgs.ofList [
          .var ⟨"ACL2", "(THE (UNSIGNED-BYTE 33) LOWER-BOUND)"⟩,
          .var ⟨"X86ISA", "EFF-ADDR"⟩,
          .var ⟨"X86ISA", "BASE"⟩,
          .var ⟨"X86ISA", "SEG-REG"⟩,
          .var ⟨"X86ISA", "NBYTES"⟩,
          .var ⟨"ACL2", "(THE (UNSIGNED-BYTE 32) UPPER-BOUND)"⟩]))
      (RawArgs.ofList [
        .var ⟨"ACL2", "(THE (UNSIGNED-BYTE 32) BASE)"⟩,
        .var ⟨"ACL2", "(THE (UNSIGNED-BYTE 32) UPPER-BOUND)"⟩,
        .var ⟨"X86ISA", "NBYTES"⟩,
        .var ⟨"X86ISA", "SEG-REG"⟩,
        .var ⟨"X86ISA", "EFF-ADDR"⟩,
        .var ⟨"ACL2", "(THE (UNSIGNED-BYTE 33) LOWER-BOUND)"⟩]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "MV-NTH"⟩
        (RawArgs.ofList [
          .quote (.integer (0)),
          .var ⟨"ACL2", "MV"⟩]),
      .call ⟨"ACL2", "MV-NTH"⟩
        (RawArgs.ofList [
          .quote (.integer (1)),
          .var ⟨"ACL2", "MV"⟩]),
      .call ⟨"ACL2", "MV-NTH"⟩
        (RawArgs.ofList [
          .quote (.integer (2)),
          .var ⟨"ACL2", "MV"⟩]),
      .var ⟨"X86ISA", "EFF-ADDR"⟩,
      .var ⟨"X86ISA", "SEG-REG"⟩,
      .var ⟨"X86ISA", "NBYTES"⟩])

def narrowFormals : List Name := [⟨"ACL2", "X"⟩]
def narrow : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (32)),
      .var ⟨"ACL2", "X"⟩])

def observations : List (Object × Object × Object × Object × Object) := [
  (Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)], Object.integer (0), Object.integer (1), Object.integer (1), Object.ofList [Object.nil, Object.integer (0)]),
  (Object.ofList [Object.integer (7), Object.integer (3), Object.integer (5)], Object.integer (3), Object.integer (1), Object.integer (3), Object.ofList [Object.nil, Object.integer (10)]),
  (Object.ofList [Object.integer (7), Object.integer (3), Object.integer (5)], Object.integer (2), Object.integer (1), Object.integer (1), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT-LIMIT-FAIL"⟩).get (by decide)), Object.ofList [Object.integer (1), Object.integer (2), Object.integer (3), Object.integer (5)]], Object.integer (0)]),
  (Object.ofList [Object.integer (7), Object.integer (3), Object.integer (5)], Object.integer (5), Object.integer (1), Object.integer (1), Object.ofList [Object.nil, Object.integer (12)]),
  (Object.ofList [Object.integer (7), Object.integer (3), Object.integer (5)], Object.integer (5), Object.integer (1), Object.integer (2), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT-LIMIT-FAIL"⟩).get (by decide)), Object.ofList [Object.integer (1), Object.integer (5), Object.integer (3), Object.integer (5)]], Object.integer (0)]),
  (Object.ofList [Object.integer (4294967295), Object.integer (0), Object.integer (4294967295)], Object.integer (1), Object.integer (3), Object.integer (1), Object.ofList [Object.nil, Object.integer (0)]),
  (Object.ofList [Object.integer (1), Object.integer (0), Object.integer (4294967295)], Object.integer (4294967295), Object.integer (3), Object.integer (2), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT-LIMIT-FAIL"⟩).get (by decide)), Object.ofList [Object.integer (3), Object.integer (4294967295), Object.integer (0), Object.integer (4294967295)]], Object.integer (0)]),
  (Object.ofList [Object.integer (0), Object.integer (4294967296), Object.integer (4294967295)], Object.integer (4294967295), Object.integer (2), Object.integer (1), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT-LIMIT-FAIL"⟩).get (by decide)), Object.ofList [Object.integer (2), Object.integer (4294967295), Object.integer (4294967296), Object.integer (4294967295)]], Object.integer (0)]),
  (Object.ofList [Object.integer (-2), Object.integer (-5), Object.integer (5)], Object.integer (-3), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT"⟩).get (by decide)), Object.integer (1), Object.ofList [Object.nil, Object.integer (4294967291)]),
  (Object.ofList [Object.integer (0), Object.integer (0), Object.integer (5)], Object.integer (6), Object.integer (2), Object.integer (0), Object.ofList [Object.nil, Object.integer (6)]),
  (Object.ofList [Object.integer (1), Object.integer (0), Object.integer (5)], Object.rational (Rat.divInt (1) 2), Object.integer (0), Object.integer (2), Object.ofList [Object.nil, Object.integer (0)]),
  (Object.ofList [Object.integer (1), Object.integer (0), Object.integer (5)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT"⟩).get (by decide)), Object.integer (1), Object.ofList [Object.nil, Object.integer (1)]),
  (Object.ofList [Object.integer (1), Object.integer (0), Object.integer (5)], Object.integer (1), Object.integer (3), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "COUNT"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (2)]),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BASE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LOWER"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UPPER"⟩).get (by decide))], Object.integer (0), Object.integer (1), Object.integer (1), Object.ofList [Object.nil, Object.integer (0)]),
  (Object.nil, Object.integer (0), Object.integer (2), Object.integer (1), Object.ofList [Object.nil, Object.integer (0)]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BOUNDS"⟩).get (by decide)), Object.integer (1), Object.integer (1), Object.integer (1), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT-LIMIT-FAIL"⟩).get (by decide)), Object.ofList [Object.integer (1), Object.integer (1), Object.nil, Object.nil]], Object.integer (0)]),
  (Object.cons (Object.integer (9)) (Object.cons (Object.integer (0)) (Object.cons (Object.integer (2)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))))), Object.integer (1), Object.integer (1), Object.integer (1), Object.ofList [Object.nil, Object.integer (10)]),
  (Object.cons (Object.integer (2)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (0), Object.integer (1), Object.integer (1), Object.ofList [Object.nil, Object.integer (2)])]

end Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Source
