-- Generated from the pinned EA-TO-LA mode and selector fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Source

open Standard Translated

def dispatchFormals : List Name := [⟨"X86ISA", "PROC-MODE"⟩, ⟨"X86ISA", "SEG-REG"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "C3-WIDE-RESULT"⟩, ⟨"ACL2", "C3-COMPAT-RESULT"⟩]
def dispatch : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "EQL"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "PROC-MODE"⟩,
        .quote (.integer (0))]))
    (.var ⟨"ACL2", "C3-WIDE-RESULT"⟩)
    (.ite
      (.call ⟨"COMMON-LISP", "EQL"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "PROC-MODE"⟩,
          .quote (.integer (1))]))
      (.ite
        (.ite
          (.call ⟨"COMMON-LISP", "NOT"⟩
            (RawArgs.ofList [
              .call ⟨"COMMON-LISP", "="⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "SEG-REG"⟩,
                  .quote (.integer (1))])]))
          (.ite
            (.call ⟨"COMMON-LISP", "NOT"⟩
              (RawArgs.ofList [
                .call ⟨"COMMON-LISP", "="⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "SEG-REG"⟩,
                    .quote (.integer (2))])]))
            (.call ⟨"COMMON-LISP", "<"⟩
              (RawArgs.ofList [
                .call ⟨"X86ISA", "SEG-VISIBLEI"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "SEG-REG"⟩,
                    .var ⟨"X86ISA", "X86"⟩]),
                .quote (.integer (4))]))
            (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
          (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .quote (.symbol ⟨"KEYWORD", "NULL-SEGMENT-SELECTOR"⟩),
                .call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "SEG-REG"⟩,
                    .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]),
            .quote (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩))]))
        (.var ⟨"ACL2", "C3-COMPAT-RESULT"⟩))
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "CONS"⟩
            (RawArgs.ofList [
              .quote (.symbol ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩),
              .call ⟨"COMMON-LISP", "CONS"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "PROC-MODE"⟩,
                  .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]),
          .quote (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩))])))

def visibleFormals : List Name := [⟨"ACL2", "I"⟩, ⟨"X86ISA", "X86"⟩]
def visible : Raw :=
  .call ⟨"X86ISA", "SEG-VISIBLEI$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "I"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def visibleAFormals : List Name := [⟨"RSTOBJ2", "IDX"⟩, ⟨"X86ISA", "X86$A"⟩]
def visibleA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "SEG-VISIBLE"⟩),
      .var ⟨"RSTOBJ2", "IDX"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def numericEqualFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def numericEqual : Raw :=
  .call ⟨"COMMON-LISP", "EQUAL"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩,
      .var ⟨"ACL2", "Y"⟩])

def dispatchCases : List (Object × Object × Object × Object × Object × Object) := [
  (Object.integer (0), Object.integer (4), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ANY"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (12)], Object.ofList [Object.nil, Object.integer (13)], Object.ofList [Object.nil, Object.integer (12)]),
  (Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT"⟩).get (by decide)), Object.nil, Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "COMPAT"⟩).get (by decide)), Object.nil),
  (Object.integer (1), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BROKEN"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (13)], Object.ofList [Object.nil, Object.integer (13)]),
  (Object.integer (1), Object.integer (2), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (13)], Object.ofList [Object.nil, Object.integer (13)]),
  (Object.integer (1), Object.integer (4), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (13)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NULL-SEGMENT-SELECTOR"⟩).get (by decide)), Object.integer (4)], Object.integer (0)]),
  (Object.integer (1), Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (0))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (13)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NULL-SEGMENT-SELECTOR"⟩).get (by decide)), Object.integer (4)], Object.integer (0)]),
  (Object.integer (1), Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (3))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (13)], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NULL-SEGMENT-SELECTOR"⟩).get (by decide)), Object.integer (4)], Object.integer (0)]),
  (Object.integer (1), Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (4))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (13)], Object.ofList [Object.nil, Object.integer (13)]),
  (Object.integer (1), Object.integer (5), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (5))) (Object.integer (65535))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (13)], Object.ofList [Object.nil, Object.integer (13)]),
  (Object.integer (1), Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (65536))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "COMPAT"⟩).get (by decide)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NULL-SEGMENT-SELECTOR"⟩).get (by decide)), Object.integer (4)], Object.integer (0)]),
  (Object.integer (1), Object.integer (4), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (4))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "COMPAT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "COMPAT"⟩).get (by decide))),
  (Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BROKEN"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "COMPAT"⟩).get (by decide)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NULL-SEGMENT-SELECTOR"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEGMENT"⟩).get (by decide))], Object.integer (0)]),
  (Object.integer (1), Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (4))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.nil, Object.nil),
  (Object.integer (2), Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (4))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "COMPAT"⟩).get (by decide)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩).get (by decide)), Object.integer (2)], Object.integer (0)]),
  (Object.integer (-1), Object.integer (4), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "COMPAT"⟩).get (by decide)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩).get (by decide)), Object.integer (-1)], Object.integer (0)]),
  (Object.rational (Rat.divInt (1) 2), Object.integer (4), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "COMPAT"⟩).get (by decide)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩).get (by decide)), Object.rational (Rat.divInt (1) 2)], Object.integer (0)]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MODE"⟩).get (by decide)), Object.integer (4), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "WIDE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "COMPAT"⟩).get (by decide)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MODE"⟩).get (by decide))], Object.integer (0)])]

def readerCases : List (Object × Object × Object) := [
  (Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (0))]], Object.integer (0)),
  (Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (3))]], Object.integer (3)),
  (Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (4))]], Object.integer (4)),
  (Object.integer (5), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (5))) (Object.integer (65535))]], Object.integer (65535)),
  (Object.integer (4), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (65536))]], Object.integer (0)),
  (Object.integer (4), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (4))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (4)),
  (Object.integer (5), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (4))) (Object.integer (4))]], Object.integer (0)),
  (Object.integer (4), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BROKEN"⟩).get (by decide)), Object.integer (0)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OTHER"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OTHER"⟩).get (by decide)))) (Object.integer (29))]], Object.integer (29))]

end Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Source
