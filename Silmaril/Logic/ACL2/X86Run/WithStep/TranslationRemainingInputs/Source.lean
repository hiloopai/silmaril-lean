-- Generated from the pinned remaining translation cache-key inputs.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs.Source

open Standard Translated

def memberEqualFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "LST"⟩]
def memberEqual : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "LST"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
    (.ite
      (.call ⟨"COMMON-LISP", "EQUAL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "LST"⟩])]))
      (.var ⟨"ACL2", "LST"⟩)
      (.call ⟨"ACL2", "MEMBER-EQUAL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .call ⟨"COMMON-LISP", "CDR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "LST"⟩])])))

def ctrFormals : List Name := [⟨"ACL2", "I"⟩, ⟨"X86ISA", "X86"⟩]
def ctr : Raw :=
  .call ⟨"X86ISA", "CTRI$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "I"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def ctrAFormals : List Name := [⟨"RSTOBJ2", "IDX"⟩, ⟨"X86ISA", "X86$A"⟩]
def ctrA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "CTR"⟩),
      .var ⟨"RSTOBJ2", "IDX"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def supervisorFormals : List Name := [⟨"X86ISA", "X86"⟩]
def supervisor : Raw :=
  .call ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def supervisorAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def supervisorA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "IMPLICIT-SUPERVISOR-ACCESS"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def n22Formals : List Name := [⟨"ACL2", "X"⟩]
def n22 : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (22)),
      .var ⟨"ACL2", "X"⟩])

def cr0FixFormals : List Name := [⟨"ACL2", "X"⟩]
def cr0Fix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (32)),
      .var ⟨"ACL2", "X"⟩])

def cr4FixFormals : List Name := [⟨"ACL2", "X"⟩]
def cr4Fix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (26)),
      .var ⟨"ACL2", "X"⟩])

def wpBitFormals : List Name := [⟨"ACL2", "X"⟩]
def wpBit : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (16))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "CR0BITS-FIX$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def smepBitFormals : List Name := [⟨"ACL2", "X"⟩]
def smepBit : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (20))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "CR4BITS-FIX$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def smapBitFormals : List Name := [⟨"ACL2", "X"⟩]
def smapBit : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (21))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "CR4BITS-FIX$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def selectorFixFormals : List Name := [⟨"ACL2", "X"⟩]
def selectorFix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (16)),
      .var ⟨"ACL2", "X"⟩])

def rplFormals : List Name := [⟨"ACL2", "X"⟩]
def rpl : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (2)),
        .quote (.integer (0))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "SEGMENT-SELECTORBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def accessFormals : List Name := [⟨"X86ISA", "R-W-X"⟩]
def access : Raw :=
  .ite
    (.call ⟨"ACL2", "MEMBER-EQUAL"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "R-W-X"⟩,
        .quote (.cons (.symbol ⟨"KEYWORD", "R"⟩) (.cons (.symbol ⟨"KEYWORD", "W"⟩) (.cons (.symbol ⟨"KEYWORD", "X"⟩) (.symbol ⟨"COMMON-LISP", "NIL"⟩))))]))
    (.var ⟨"X86ISA", "R-W-X"⟩)
    (.quote (.symbol ⟨"KEYWORD", "R"⟩))

def supervisorReadFormals : List Name := [⟨"X86ISA", "X86"⟩]
def supervisorRead : Raw :=
  .call ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def cr0Formals : List Name := [⟨"X86ISA", "X86"⟩]
def cr0 : Raw :=
  .call ⟨"X86ISA", "N32$INLINE"⟩
    (RawArgs.ofList [
      .call ⟨"X86ISA", "CTRI"⟩
        (RawArgs.ofList [
          .quote (.integer (0)),
          .var ⟨"X86ISA", "X86"⟩])])

def cr4Formals : List Name := [⟨"X86ISA", "X86"⟩]
def cr4 : Raw :=
  .call ⟨"X86ISA", "N22$INLINE"⟩
    (RawArgs.ofList [
      .call ⟨"X86ISA", "CTRI"⟩
        (RawArgs.ofList [
          .quote (.integer (4)),
          .var ⟨"X86ISA", "X86"⟩])])

def cplFormals : List Name := [⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "X86"⟩]
def cpl : Raw :=
  .ite
    (.var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩)
    (.quote (.integer (0)))
    (.call ⟨"X86ISA", "SEGMENT-SELECTORBITS->RPL$INLINE"⟩
      (RawArgs.ofList [
        .call ⟨"X86ISA", "SEG-VISIBLEI"⟩
          (RawArgs.ofList [
            .quote (.integer (1)),
            .var ⟨"X86ISA", "X86"⟩])]))

def supervisorBitFormals : List Name := [⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩]
def supervisorBit : Raw :=
  .ite
    (.var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩)
    (.quote (.integer (1)))
    (.quote (.integer (0)))

def wpFormals : List Name := [⟨"X86ISA", "CR0"⟩]
def wp : Raw :=
  .call ⟨"X86ISA", "CR0BITS->WP$INLINE"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "CR0"⟩])

def smepFormals : List Name := [⟨"X86ISA", "CR4"⟩]
def smep : Raw :=
  .call ⟨"X86ISA", "CR4BITS->SMEP$INLINE"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "CR4"⟩])

def smapFormals : List Name := [⟨"X86ISA", "CR4"⟩]
def smap : Raw :=
  .call ⟨"X86ISA", "CR4BITS->SMAP$INLINE"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "CR4"⟩])

def checkedInputsName : Name := ⟨"ACL2", "C3-CHECKED-TRANSLATION-KEY-INPUTS"⟩
def selectFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩]
def select : Raw :=
  let linear := Raw.var ⟨"X86ISA", "LIN-ADDR"⟩
  let state := Raw.var ⟨"X86ISA", "X86"⟩
  let miss := Raw.var ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩
  .lambda (selectFormals ++ [⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "CR0"⟩, ⟨"X86ISA", "CR4"⟩])
    (.call checkedInputsName
      (RawArgs.ofList [linear, wp, smep, smap, supervisorBit, .var ⟨"X86ISA", "R-W-X"⟩,
        cpl, state, miss]))
    (RawArgs.ofList [linear, access, state, miss, supervisorRead, cr0, cr4])

def observations : List (Object × Object × Object × Object × List Object × Object) := [
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (20497), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (24593), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"ACL2", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.integer (3), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide))], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "MISS"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (0)], Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "MISS"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (4295032832)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (1), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (4113), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (4295032832)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (4))) (Object.integer (5242880)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (8209), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (4))) (Object.integer (5242880)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (4))) (Object.integer (6291456)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (12305), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (4))) (Object.integer (6291456)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (1))) (Object.integer (65535)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (3)], Object.ofList [Object.nil, Object.integer (32785), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (1))) (Object.integer (65535)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "IMPLICIT-SUPERVISOR-ACCESS"⟩).get (by decide))]) (Object.truth), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (1))) (Object.integer (65535)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (16401), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "IMPLICIT-SUPERVISOR-ACCESS"⟩).get (by decide))]) (Object.truth), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (1))) (Object.integer (65535)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (65536)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (4))) (Object.integer (3145728)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "IMPLICIT-SUPERVISOR-ACCESS"⟩).get (by decide))]) (Object.truth), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (1))) (Object.integer (3)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.integer (0)], Object.ofList [Object.nil, Object.integer (28689), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (65536)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (4))) (Object.integer (3145728)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "IMPLICIT-SUPERVISOR-ACCESS"⟩).get (by decide))]) (Object.truth), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (1))) (Object.integer (3)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (0))) (Object.rational (Rat.divInt (1) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))) (Object.integer (4))) (Object.integer (3145728)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "IMPLICIT-SUPERVISOR-ACCESS"⟩).get (by decide))]) (Object.truth), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-VISIBLE"⟩).get (by decide))) (Object.integer (1))) (Object.integer (3)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.cons (Object.cons (Object.integer (2)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (4)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (32)) (Object.integer (4))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (6))) (Object.cons (Object.cons (Object.integer (167)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (768)) (Object.integer (8))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.integer (0)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide))),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), [Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.integer (0)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)))]

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs.Source
