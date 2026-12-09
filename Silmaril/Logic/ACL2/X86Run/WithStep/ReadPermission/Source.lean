-- Generated from the pinned RME08 permission fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission.Source

open Standard Translated

def deniedFormals : List Name := [⟨"X86ISA", "PROC-MODE"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "R-X"⟩, ⟨"X86ISA", "X86"⟩]
def denied : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "/="⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "PROC-MODE"⟩,
        .quote (.integer (0))]))
    (.ite
      (.call ⟨"COMMON-LISP", "="⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "SEG-REG"⟩,
          .quote (.integer (1))]))
      (.ite
        (.call ⟨"COMMON-LISP", "EQ"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "R-X"⟩,
            .quote (.symbol ⟨"KEYWORD", "R"⟩)]))
        (.lambda [⟨"X86ISA", "ATTR"⟩]
          (.lambda [⟨"ACL2", "R"⟩]
            (.call ⟨"COMMON-LISP", "="⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "R"⟩,
                .quote (.integer (0))]))
            (RawArgs.ofList [
              .call ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->R$INLINE"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "ATTR"⟩])]))
          (RawArgs.ofList [
            .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
              (RawArgs.ofList [
                .quote (.integer (16)),
                .call ⟨"X86ISA", "SEG-HIDDEN-ATTRI"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "SEG-REG"⟩,
                    .var ⟨"X86ISA", "X86"⟩])])]))
        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

def guardedFormals : List Name := [⟨"X86ISA", "PROC-MODE"⟩, ⟨"X86ISA", "EFF-ADDR"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "R-X"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "C3-READ-CONTINUATION"⟩]
def guarded : Raw :=
  .ite denied
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .quote (.symbol ⟨"KEYWORD", "EXECUTE-ONLY-CODE-SEGMENT"⟩),
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "EFF-ADDR"⟩,
                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]),
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .quote (.integer (0)),
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "X86"⟩,
                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
    (.var ⟨"ACL2", "C3-READ-CONTINUATION"⟩)

def descriptorRFormals : List Name := [⟨"ACL2", "X"⟩]
def descriptorR : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (1))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def descriptorFixFormals : List Name := [⟨"ACL2", "X"⟩]
def descriptorFix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (16)),
      .var ⟨"ACL2", "X"⟩])

def numericNotEqualFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def numericNotEqual : Raw :=
  .call ⟨"COMMON-LISP", "NOT"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "EQUAL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .var ⟨"ACL2", "Y"⟩])])

def observations : List (Object × Object × Object × Object × Object × Object × Object × Object) := [
  (Object.integer (1), Object.integer (17), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide)), Object.truth, Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "EXECUTE-ONLY-CODE-SEGMENT"⟩).get (by decide)), Object.integer (17)], Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]]]),
  (Object.integer (1), Object.integer (-17), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (2))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide))),
  (Object.integer (0), Object.integer (17), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide))),
  (Object.integer (1), Object.integer (17), Object.integer (2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide))),
  (Object.integer (1), Object.integer (17), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide))),
  (Object.integer (1), Object.integer (17), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"ACL2", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide))),
  (Object.integer (1), Object.integer (17), Object.rational (Rat.divInt (3) 2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide))),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MODE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide)), Object.truth, Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "EXECUTE-ONLY-CODE-SEGMENT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide))], Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]]]),
  (Object.rational (Rat.divInt (3) 2), Object.rational (Rat.divInt (1) 2), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]], Object.nil, Object.truth, Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "EXECUTE-ONLY-CODE-SEGMENT"⟩).get (by decide)), Object.rational (Rat.divInt (1) 2)], Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]]]),
  (Object.integer (-1), Object.integer (0), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.nil, Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "VALUE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.truth, Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "EXECUTE-ONLY-CODE-SEGMENT"⟩).get (by decide)), Object.integer (0)], Object.integer (0), Object.nil]),
  (Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide)), Object.truth, Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "EXECUTE-ONLY-CODE-SEGMENT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide))], Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.integer (1), Object.integer (17), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.rational (Rat.divInt (3) 2))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide)), Object.truth, Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "EXECUTE-ONLY-CODE-SEGMENT"⟩).get (by decide)), Object.integer (17)], Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.rational (Rat.divInt (3) 2))]]]),
  (Object.integer (1), Object.integer (17), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (65538))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CONTINUE"⟩).get (by decide)), Object.truth, Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "EXECUTE-ONLY-CODE-SEGMENT"⟩).get (by decide)), Object.integer (17)], Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (65538))]]]),
  (Object.integer (1), Object.integer (17), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (2))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "VALUE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.nil, Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "VALUE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))),
  (Object.integer (1), Object.integer (17), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "VALUE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.truth, Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "EXECUTE-ONLY-CODE-SEGMENT"⟩).get (by decide)), Object.integer (17)], Object.integer (0), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))])]

end Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission.Source
