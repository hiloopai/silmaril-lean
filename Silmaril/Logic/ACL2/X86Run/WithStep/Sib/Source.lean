-- Generated from the pinned logical SIB fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Sib.Source

open Standard Translated

def predicateName : Name := ⟨"X86ISA", "X86-DECODE-SIB-P"⟩
def predicateFormals : List Name := [⟨"X86ISA", "MODR/M"⟩, ⟨"X86ISA", "16-BIT-ADDRESSP"⟩]
def predicate : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "MODR/M"⟩, ⟨"X86ISA", "16-BIT-ADDRESSP"⟩]
    (.ite
      (.call ⟨"COMMON-LISP", "NOT"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "16-BIT-ADDRESSP"⟩]))
      (.lambda [⟨"X86ISA", "R/M"⟩, ⟨"X86ISA", "MODR/M"⟩]
        (.lambda [⟨"COMMON-LISP", "MOD"⟩, ⟨"X86ISA", "R/M"⟩]
          (.ite
            (.call ⟨"COMMON-LISP", "EQL"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "R/M"⟩,
                .quote (.integer (4))]))
            (.call ⟨"COMMON-LISP", "NOT"⟩
              (RawArgs.ofList [
                .call ⟨"COMMON-LISP", "EQL"⟩
                  (RawArgs.ofList [
                    .var ⟨"COMMON-LISP", "MOD"⟩,
                    .quote (.integer (3))])]))
            (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "MODR/M->MOD$INLINE"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "MODR/M"⟩]),
            .var ⟨"X86ISA", "R/M"⟩]))
        (RawArgs.ofList [
          .call ⟨"X86ISA", "MODR/M->R/M$INLINE"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "MODR/M"⟩]),
          .var ⟨"X86ISA", "MODR/M"⟩]))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "X86-DECODE-SIB-P"⟩),
      .var ⟨"X86ISA", "MODR/M"⟩,
      .var ⟨"X86ISA", "16-BIT-ADDRESSP"⟩])

def modFieldName : Name := ⟨"X86ISA", "MODR/M->MOD$INLINE"⟩
def modFieldFormals : List Name := [⟨"ACL2", "X"⟩]
def modField : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (2)),
        .quote (.integer (6))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "MODR/M-FIX$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def rmFieldName : Name := ⟨"X86ISA", "MODR/M->R/M$INLINE"⟩
def rmFieldFormals : List Name := [⟨"ACL2", "X"⟩]
def rmField : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (3)),
        .quote (.integer (0))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "MODR/M-FIX$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def fixByteName : Name := ⟨"X86ISA", "MODR/M-FIX$INLINE"⟩
def fixByteFormals : List Name := [⟨"ACL2", "X"⟩]
def fixByte : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (8)),
      .var ⟨"ACL2", "X"⟩])

def observations : List (Object × Object × Object × Object × Object × Object) := [
  (Object.integer (4), Object.nil, Object.truth, Object.integer (0), Object.integer (4), Object.integer (4)),
  (Object.integer (68), Object.nil, Object.truth, Object.integer (1), Object.integer (4), Object.integer (68)),
  (Object.integer (132), Object.nil, Object.truth, Object.integer (2), Object.integer (4), Object.integer (132)),
  (Object.integer (196), Object.nil, Object.nil, Object.integer (3), Object.integer (4), Object.integer (196)),
  (Object.integer (5), Object.nil, Object.nil, Object.integer (0), Object.integer (5), Object.integer (5)),
  (Object.integer (4), Object.truth, Object.nil, Object.integer (0), Object.integer (4), Object.integer (4)),
  (Object.integer (4), Object.integer (0), Object.nil, Object.integer (0), Object.integer (4), Object.integer (4)),
  (Object.integer (4), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-NIL"⟩).get (by decide)), Object.nil, Object.integer (0), Object.integer (4), Object.integer (4)),
  (Object.integer (260), Object.nil, Object.truth, Object.integer (0), Object.integer (4), Object.integer (4)),
  (Object.integer (-124), Object.nil, Object.truth, Object.integer (2), Object.integer (4), Object.integer (132)),
  (Object.nil, Object.nil, Object.nil, Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.rational (Rat.divInt (4) 3), Object.nil, Object.nil, Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.nil, Object.nil, Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.cons (Object.integer (4)) (Object.integer (0)), Object.nil, Object.nil, Object.integer (0), Object.integer (0), Object.integer (0))]

end Silmaril.Logic.ACL2.X86Run.WithStep.Sib.Source
