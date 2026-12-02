-- Generated from the pinned 64-bit address candidate fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Source

open Standard Translated

def candidateFormals : List Name := [⟨"X86ISA", "EFF-ADDR"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"ACL2", "C3-BOUNDS"⟩]
def candidate : Raw :=
  .ite
    (.ite
      (.call ⟨"COMMON-LISP", "EQL"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "SEG-REG"⟩,
          .quote (.integer (4))]))
      (.call ⟨"COMMON-LISP", "EQL"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "SEG-REG"⟩,
          .quote (.integer (4))]))
      (.call ⟨"COMMON-LISP", "EQL"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "SEG-REG"⟩,
          .quote (.integer (5))])))
    (.lambda [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "EFF-ADDR"⟩]
      (.lambda [⟨"X86ISA", "BASE"⟩, ⟨"ACL2", "IGNORE-0"⟩, ⟨"ACL2", "IGNORE-1"⟩, ⟨"X86ISA", "EFF-ADDR"⟩]
        (.call ⟨"X86ISA", "I64$INLINE"⟩
          (RawArgs.ofList [
            .call ⟨"ACL2", "BINARY-+"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "BASE"⟩,
                .call ⟨"X86ISA", "N64$INLINE"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "EFF-ADDR"⟩])])]))
        (RawArgs.ofList [
          .call ⟨"ACL2", "MV-NTH"⟩
            (RawArgs.ofList [
              .quote (.integer (0)),
              .var ⟨"ACL2", "MV"⟩]),
          .call ⟨"ACL2", "HIDE"⟩
            (RawArgs.ofList [
              .call ⟨"ACL2", "MV-NTH"⟩
                (RawArgs.ofList [
                  .quote (.integer (1)),
                  .var ⟨"ACL2", "MV"⟩])]),
          .call ⟨"ACL2", "HIDE"⟩
            (RawArgs.ofList [
              .call ⟨"ACL2", "MV-NTH"⟩
                (RawArgs.ofList [
                  .quote (.integer (2)),
                  .var ⟨"ACL2", "MV"⟩])]),
          .var ⟨"X86ISA", "EFF-ADDR"⟩]))
      (RawArgs.ofList [
        .var ⟨"ACL2", "C3-BOUNDS"⟩,
        .var ⟨"X86ISA", "EFF-ADDR"⟩]))
    (.var ⟨"X86ISA", "EFF-ADDR"⟩)

def boundsFormals : List Name := [⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "X86"⟩]
def bounds : Raw :=
  .ite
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
      (.quote (.cons (.integer (0)) (.cons (.integer (0)) (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩))))))

def unsigned64Formals : List Name := [⟨"ACL2", "X"⟩]
def unsigned64 : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (64)),
      .var ⟨"ACL2", "X"⟩])

def signed64Formals : List Name := [⟨"ACL2", "X"⟩]
def signed64 : Raw :=
  .call ⟨"ACL2", "LOGEXT"⟩
    (RawArgs.ofList [
      .quote (.integer (64)),
      .var ⟨"ACL2", "X"⟩])

def hideFormals : List Name := [⟨"ACL2", "X"⟩]
def hide : Raw :=
  .var ⟨"ACL2", "X"⟩

def candidateCases : List (Object × Object × Object × Object) := [
  (Object.integer (17), Object.integer (1), Object.ofList [Object.integer (99), Object.integer (0), Object.integer (0)], Object.integer (17)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT"⟩).get (by decide)), Object.ofList [Object.integer (99), Object.integer (0), Object.integer (0)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide))),
  (Object.integer (7), Object.integer (4), Object.ofList [Object.integer (2), Object.integer (0), Object.integer (0)], Object.integer (9)),
  (Object.integer (-1), Object.integer (5), Object.ofList [Object.integer (1), Object.integer (0), Object.integer (0)], Object.integer (0)),
  (Object.integer (-1), Object.integer (4), Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)], Object.integer (-1)),
  (Object.integer (1), Object.integer (4), Object.ofList [Object.integer (9223372036854775807), Object.integer (0), Object.integer (0)], Object.integer (-9223372036854775808)),
  (Object.integer (-1), Object.integer (5), Object.ofList [Object.integer (9223372036854775808), Object.integer (0), Object.integer (0)], Object.integer (9223372036854775807)),
  (Object.integer (1), Object.integer (5), Object.ofList [Object.integer (18446744073709551615), Object.integer (0), Object.integer (0)], Object.integer (0)),
  (Object.integer (18446744073709551616), Object.integer (4), Object.ofList [Object.integer (7), Object.integer (0), Object.integer (0)], Object.integer (7)),
  (Object.integer (18446744073709551618), Object.integer (5), Object.cons (Object.integer (3)) (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "IGNORED"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))), Object.integer (5)),
  (Object.rational (Rat.divInt (1) 2), Object.integer (4), Object.ofList [Object.integer (3), Object.integer (0), Object.integer (0)], Object.integer (3)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.integer (5), Object.ofList [Object.integer (3), Object.integer (0), Object.integer (0)], Object.integer (3)),
  (Object.integer (9), Object.integer (4), Object.nil, Object.integer (9)),
  (Object.integer (9), Object.integer (5), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BOUNDS"⟩).get (by decide)), Object.integer (9)),
  (Object.integer (9), Object.integer (5), Object.ofList [Object.rational (Rat.divInt (1) 2), Object.integer (0), Object.integer (0)], Object.integer (0)),
  (Object.integer (9), Object.integer (4), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BASE"⟩).get (by decide)), Object.integer (0), Object.integer (0)], Object.integer (9)),
  (Object.integer (1), Object.rational (Rat.divInt (9) 2), Object.ofList [Object.integer (42), Object.integer (0), Object.integer (0)], Object.integer (1)),
  (Object.integer (1), Object.integer (4), Object.cons (Object.integer (2)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (3))]

def boundsCases : List (Object × Object × Object) := [
  (Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (9223372036854775807))]], Object.ofList [Object.integer (1), Object.integer (0), Object.integer (0)]),
  (Object.integer (5), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (9223372036854775807))]], Object.ofList [Object.integer (9223372036854775807), Object.integer (0), Object.integer (0)]),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (9223372036854775807))]], Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (9223372036854775807))]], Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)]),
  (Object.integer (4), Object.nil, Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)]),
  (Object.integer (5), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OBJECT"⟩).get (by decide)), Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)]),
  (Object.integer (4), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (4)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (5))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.ofList [Object.integer (4), Object.integer (0), Object.integer (0)]),
  (Object.integer (5), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (1))) (Object.rational (Rat.divInt (1) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (5))]], Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)]),
  (Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (18446744073709551616)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (5))]], Object.ofList [Object.integer (0), Object.integer (0), Object.integer (0)])]

end Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Source
