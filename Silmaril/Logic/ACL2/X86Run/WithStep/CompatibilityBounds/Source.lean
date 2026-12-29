-- Generated from the pinned segment-bounds fixture.
module

public import Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.Source

open Standard Translated

def continuationFormals : List Name := [⟨"X86ISA", "PROC-MODE"⟩, ⟨"X86ISA", "EFF-ADDR"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "NBYTES"⟩, ⟨"X86ISA", "X86"⟩]
def continuation : Raw :=
  .lambda [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "EFF-ADDR"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "NBYTES"⟩] SegmentInterval.Source.continuation
    (RawArgs.ofList [
      .call ⟨"X86ISA", "SEGMENT-BASE-AND-BOUNDS$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "PROC-MODE"⟩,
            .var ⟨"X86ISA", "SEG-REG"⟩,
            .var ⟨"X86ISA", "X86"⟩]),
      .var ⟨"X86ISA", "EFF-ADDR"⟩,
      .var ⟨"X86ISA", "SEG-REG"⟩,
      .var ⟨"X86ISA", "NBYTES"⟩])

def boundsFormals : List Name := [⟨"X86ISA", "PROC-MODE"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "X86"⟩]
def bounds : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "EQL"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "PROC-MODE"⟩,
        .quote (.integer (0))]))
    (.ite
      (.call ⟨"COMMON-LISP", "EQL"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "SEG-REG"⟩,
          .quote (.integer (4))]))
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .call ⟨"X86ISA", "MSRI"⟩
            (RawArgs.ofList [
              .quote (.integer (1)),
              .var ⟨"X86ISA", "X86"⟩]),
          .quote (.cons (.integer (0)) (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩)))]))
      (.ite
        (.call ⟨"COMMON-LISP", "EQL"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "SEG-REG"⟩,
            .quote (.integer (5))]))
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .call ⟨"X86ISA", "MSRI"⟩
              (RawArgs.ofList [
                .quote (.integer (2)),
                .var ⟨"X86ISA", "X86"⟩]),
            .quote (.cons (.integer (0)) (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩)))]))
        (.quote (.cons (.integer (0)) (.cons (.integer (0)) (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩)))))))
    (.ite
      (.call ⟨"COMMON-LISP", "EQL"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "PROC-MODE"⟩,
          .quote (.integer (1))]))
      (.lambda [⟨"X86ISA", "BASE"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "SEG-REG"⟩]
        (.lambda [⟨"X86ISA", "LIMIT"⟩, ⟨"X86ISA", "BASE"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "SEG-REG"⟩]
          (.lambda [⟨"X86ISA", "ATTR"⟩, ⟨"X86ISA", "BASE"⟩, ⟨"X86ISA", "LIMIT"⟩, ⟨"X86ISA", "SEG-REG"⟩]
            (.lambda [⟨"X86ISA", "D/B"⟩, ⟨"X86ISA", "LIMIT"⟩, ⟨"X86ISA", "BASE"⟩, ⟨"X86ISA", "ATTR"⟩, ⟨"X86ISA", "SEG-REG"⟩]
              (.lambda [⟨"ACL2", "E"⟩, ⟨"X86ISA", "D/B"⟩, ⟨"X86ISA", "BASE"⟩, ⟨"X86ISA", "LIMIT"⟩]
                (.lambda [⟨"X86ISA", "LOWER"⟩, ⟨"X86ISA", "BASE"⟩, ⟨"X86ISA", "LIMIT"⟩, ⟨"X86ISA", "D/B"⟩, ⟨"ACL2", "E"⟩]
                  (.lambda [⟨"X86ISA", "UPPER"⟩, ⟨"X86ISA", "LOWER"⟩, ⟨"X86ISA", "BASE"⟩]
                    (.call ⟨"COMMON-LISP", "CONS"⟩
                      (RawArgs.ofList [
                        .call ⟨"X86ISA", "N32$INLINE"⟩
                          (RawArgs.ofList [
                            .var ⟨"X86ISA", "BASE"⟩]),
                        .call ⟨"COMMON-LISP", "CONS"⟩
                          (RawArgs.ofList [
                            .var ⟨"X86ISA", "LOWER"⟩,
                            .call ⟨"COMMON-LISP", "CONS"⟩
                              (RawArgs.ofList [
                                .var ⟨"X86ISA", "UPPER"⟩,
                                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
                    (RawArgs.ofList [
                      .ite
                        (.call ⟨"COMMON-LISP", "="⟩
                          (RawArgs.ofList [
                            .var ⟨"ACL2", "E"⟩,
                            .quote (.integer (1))]))
                        (.ite
                          (.call ⟨"COMMON-LISP", "="⟩
                            (RawArgs.ofList [
                              .var ⟨"X86ISA", "D/B"⟩,
                              .quote (.integer (1))]))
                          (.quote (.integer (4294967295)))
                          (.quote (.integer (65535))))
                        (.var ⟨"X86ISA", "LIMIT"⟩),
                      .var ⟨"X86ISA", "LOWER"⟩,
                      .var ⟨"X86ISA", "BASE"⟩]))
                  (RawArgs.ofList [
                    .ite
                      (.call ⟨"COMMON-LISP", "="⟩
                        (RawArgs.ofList [
                          .var ⟨"ACL2", "E"⟩,
                          .quote (.integer (1))]))
                      (.call ⟨"ACL2", "BINARY-+"⟩
                        (RawArgs.ofList [
                          .quote (.integer (1)),
                          .var ⟨"X86ISA", "LIMIT"⟩]))
                      (.quote (.integer (0))),
                    .var ⟨"X86ISA", "BASE"⟩,
                    .var ⟨"X86ISA", "LIMIT"⟩,
                    .var ⟨"X86ISA", "D/B"⟩,
                    .var ⟨"ACL2", "E"⟩]))
                (RawArgs.ofList [
                  .ite
                    (.call ⟨"COMMON-LISP", "="⟩
                      (RawArgs.ofList [
                        .var ⟨"X86ISA", "SEG-REG"⟩,
                        .quote (.integer (1))]))
                    (.quote (.integer (0)))
                    (.call ⟨"X86ISA", "DATA-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->E$INLINE"⟩
                      (RawArgs.ofList [
                        .var ⟨"X86ISA", "ATTR"⟩])),
                  .var ⟨"X86ISA", "D/B"⟩,
                  .var ⟨"X86ISA", "BASE"⟩,
                  .var ⟨"X86ISA", "LIMIT"⟩]))
              (RawArgs.ofList [
                .ite
                  (.call ⟨"COMMON-LISP", "="⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "SEG-REG"⟩,
                      .quote (.integer (1))]))
                  (.call ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->D$INLINE"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "ATTR"⟩]))
                  (.call ⟨"X86ISA", "DATA-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->D/B$INLINE"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "ATTR"⟩])),
                .var ⟨"X86ISA", "LIMIT"⟩,
                .var ⟨"X86ISA", "BASE"⟩,
                .var ⟨"X86ISA", "ATTR"⟩,
                .var ⟨"X86ISA", "SEG-REG"⟩]))
            (RawArgs.ofList [
              .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
                (RawArgs.ofList [
                  .quote (.integer (16)),
                  .call ⟨"X86ISA", "SEG-HIDDEN-ATTRI"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "SEG-REG"⟩,
                      .var ⟨"X86ISA", "X86"⟩])]),
              .var ⟨"X86ISA", "BASE"⟩,
              .var ⟨"X86ISA", "LIMIT"⟩,
              .var ⟨"X86ISA", "SEG-REG"⟩]))
          (RawArgs.ofList [
            .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
              (RawArgs.ofList [
                .quote (.integer (32)),
                .call ⟨"X86ISA", "SEG-HIDDEN-LIMITI"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "SEG-REG"⟩,
                    .var ⟨"X86ISA", "X86"⟩])]),
            .var ⟨"X86ISA", "BASE"⟩,
            .var ⟨"X86ISA", "X86"⟩,
            .var ⟨"X86ISA", "SEG-REG"⟩]))
        (RawArgs.ofList [
          .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
            (RawArgs.ofList [
              .quote (.integer (64)),
              .call ⟨"X86ISA", "SEG-HIDDEN-BASEI"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "SEG-REG"⟩,
                  .var ⟨"X86ISA", "X86"⟩])]),
          .var ⟨"X86ISA", "X86"⟩,
          .var ⟨"X86ISA", "SEG-REG"⟩]))
      (.quote (.cons (.integer (0)) (.cons (.integer (0)) (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩))))))

def segmentBaseFormals : List Name := [⟨"ACL2", "I"⟩, ⟨"X86ISA", "X86"⟩]
def segmentBase : Raw :=
  .call ⟨"X86ISA", "SEG-HIDDEN-BASEI$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "I"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def segmentBaseAFormals : List Name := [⟨"RSTOBJ2", "IDX"⟩, ⟨"X86ISA", "X86$A"⟩]
def segmentBaseA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩),
      .var ⟨"RSTOBJ2", "IDX"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def descriptorDBFormals : List Name := [⟨"ACL2", "X"⟩]
def descriptorDB : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (10))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "DATA-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def descriptorEFormals : List Name := [⟨"ACL2", "X"⟩]
def descriptorE : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (2))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "DATA-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def descriptorFixFormals : List Name := [⟨"ACL2", "X"⟩]
def descriptorFix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (16)),
      .var ⟨"ACL2", "X"⟩])

def boundsCases : List (Object × Object × Object × Object) := [
  (Object.integer (1), Object.integer (2), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (12379813738877118345)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (37))]], Object.ofList [Object.integer (591751049), Object.integer (0), Object.integer (37)]),
  (Object.integer (1), Object.integer (2), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (4)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (41)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (30))]], Object.ofList [Object.integer (41), Object.integer (31), Object.integer (65535)]),
  (Object.integer (1), Object.integer (2), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1028)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (41)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (30))]], Object.ofList [Object.integer (41), Object.integer (31), Object.integer (4294967295)]),
  (Object.integer (1), Object.integer (2), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (-1))]], Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)]),
  (Object.integer (1), Object.integer (2), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ATTR"⟩).get (by decide))), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.rational (Rat.divInt (1) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LIMIT"⟩).get (by decide)))]], Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)]),
  (Object.integer (1), Object.integer (2), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1028)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (7)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (37))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.ofList [Object.integer (7), Object.integer (38), Object.integer (4294967295)]),
  (Object.integer (1), Object.integer (2), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1028)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (18446744073709551615)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (4294967295))]], Object.ofList [Object.integer (4294967295), Object.integer (4294967296), Object.integer (4294967295)]),
  (Object.integer (1), Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1028)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (1))) (Object.integer (11)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (1))) (Object.integer (31))]], Object.ofList [Object.integer (11), Object.integer (0), Object.integer (31)]),
  (Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1028)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (7)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (37))]], Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)]),
  (Object.integer (1), Object.integer (2), Object.nil, Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)]),
  (Object.integer (1), Object.integer (2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)]),
  (Object.integer (0), Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (7)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (9))]], Object.ofList [Object.integer (7), Object.integer (0), Object.integer (0)]),
  (Object.integer (0), Object.integer (5), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (7)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (9))]], Object.ofList [Object.integer (9), Object.integer (0), Object.integer (0)]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MODE"⟩).get (by decide)), Object.integer (2), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1028)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (11)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (31))]], Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)]),
  (Object.rational (Rat.divInt (3) 2), Object.integer (2), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1028)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (11)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (31))]], Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)])]

def continuationCases : List (Object × Object × Object × Object × Object) := [
  (Object.integer (29), Object.integer (2), Object.integer (2), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (4096)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (30))]], Object.ofList [Object.nil, Object.integer (4125)]),
  (Object.integer (29), Object.integer (2), Object.integer (3), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (4096)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (30))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT-LIMIT-FAIL"⟩).get (by decide)), Object.ofList [Object.integer (2), Object.integer (29), Object.integer (0), Object.integer (30)]], Object.integer (0)]),
  (Object.integer (31), Object.integer (2), Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (4)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (4096)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (30))]], Object.ofList [Object.nil, Object.integer (4127)]),
  (Object.integer (30), Object.integer (2), Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1028)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (4096)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (30))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT-LIMIT-FAIL"⟩).get (by decide)), Object.ofList [Object.integer (2), Object.integer (30), Object.integer (31), Object.integer (4294967295)]], Object.integer (0)]),
  (Object.integer (65535), Object.integer (2), Object.integer (2), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (4)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (4096)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (30))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT-LIMIT-FAIL"⟩).get (by decide)), Object.ofList [Object.integer (2), Object.integer (65535), Object.integer (31), Object.integer (65535)]], Object.integer (0)]),
  (Object.integer (-1), Object.integer (2), Object.rational (Rat.divInt (3) 2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT-LIMIT-FAIL"⟩).get (by decide)), Object.ofList [Object.integer (2), Object.integer (-1), Object.integer (0), Object.integer (0)]], Object.integer (0)]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SIZE"⟩).get (by decide)), Object.nil, Object.ofList [Object.nil, Object.integer (0)]),
  (Object.integer (29), Object.integer (2), Object.integer (2), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-BASE"⟩).get (by decide))) (Object.integer (2))) (Object.integer (4096)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))) (Object.integer (2))) (Object.integer (30))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.ofList [Object.nil, Object.integer (4125)])]

end Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.Source
