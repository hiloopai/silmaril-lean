-- Generated from the pinned logical operation-mode fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Source

open Standard Translated

def modeName : Name := ⟨"X86ISA", "X86-OPERATION-MODE"⟩
def modeFormals : List Name := [⟨"X86ISA", "X86"⟩]
def mode : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "X86"⟩]
    (.ite
      (.call ⟨"X86ISA", "64-BIT-MODEP"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "X86"⟩]))
      (.quote (.integer (0)))
      (.quote (.integer (1))))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "X86-OPERATION-MODE"⟩),
      .var ⟨"X86ISA", "X86"⟩])

def mode64Name : Name := ⟨"X86ISA", "64-BIT-MODEP"⟩
def mode64Formals : List Name := [⟨"X86ISA", "X86"⟩]
def mode64 : Raw :=
  .lambda [⟨"X86ISA", "IA32_EFER"⟩, ⟨"X86ISA", "X86"⟩]
    (.lambda [⟨"X86ISA", "IA32_EFER.LMA"⟩, ⟨"X86ISA", "X86"⟩]
      (.lambda [⟨"X86ISA", "CS-ATTR"⟩, ⟨"X86ISA", "IA32_EFER.LMA"⟩]
        (.lambda [⟨"X86ISA", "CS.L"⟩, ⟨"X86ISA", "IA32_EFER.LMA"⟩]
          (.ite
            (.call ⟨"COMMON-LISP", "EQUAL"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "IA32_EFER.LMA"⟩,
                .quote (.integer (1))]))
            (.call ⟨"COMMON-LISP", "EQUAL"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "CS.L"⟩,
                .quote (.integer (1))]))
            (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->L$INLINE"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "CS-ATTR"⟩]),
            .var ⟨"X86ISA", "IA32_EFER.LMA"⟩]))
        (RawArgs.ofList [
          .call ⟨"X86ISA", "SEG-HIDDEN-ATTRI"⟩
            (RawArgs.ofList [
              .quote (.integer (1)),
              .var ⟨"X86ISA", "X86"⟩]),
          .var ⟨"X86ISA", "IA32_EFER.LMA"⟩]))
      (RawArgs.ofList [
        .call ⟨"X86ISA", "IA32_EFERBITS->LMA$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "IA32_EFER"⟩]),
        .var ⟨"X86ISA", "X86"⟩]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "N12$INLINE"⟩
        (RawArgs.ofList [
          .call ⟨"X86ISA", "MSRI"⟩
            (RawArgs.ofList [
              .quote (.integer (0)),
              .var ⟨"X86ISA", "X86"⟩])]),
      .var ⟨"X86ISA", "X86"⟩])

def msrName : Name := ⟨"X86ISA", "MSRI"⟩
def msrFormals : List Name := [⟨"ACL2", "I"⟩, ⟨"X86ISA", "X86"⟩]
def msr : Raw :=
  .call ⟨"X86ISA", "MSRI$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "I"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def msrAName : Name := ⟨"X86ISA", "MSRI$A"⟩
def msrAFormals : List Name := [⟨"RSTOBJ2", "IDX"⟩, ⟨"X86ISA", "X86$A"⟩]
def msrA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "MSR"⟩),
      .var ⟨"RSTOBJ2", "IDX"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def n12Name : Name := ⟨"X86ISA", "N12$INLINE"⟩
def n12Formals : List Name := [⟨"ACL2", "X"⟩]
def n12 : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (12)),
      .var ⟨"ACL2", "X"⟩])

def descriptorLName : Name := ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->L$INLINE"⟩
def descriptorLFormals : List Name := [⟨"ACL2", "X"⟩]
def descriptorL : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (9))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def eferLmaName : Name := ⟨"X86ISA", "IA32_EFERBITS->LMA$INLINE"⟩
def eferLmaFormals : List Name := [⟨"ACL2", "X"⟩]
def eferLma : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (10))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "IA32_EFERBITS-FIX$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def eferFixName : Name := ⟨"X86ISA", "IA32_EFERBITS-FIX$INLINE"⟩
def eferFixFormals : List Name := [⟨"ACL2", "X"⟩]
def eferFix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (12)),
      .var ⟨"ACL2", "X"⟩])

def observations : List (Object × Object × Object × Object × Object) := [
  (Object.nil, Object.integer (0), Object.integer (0), Object.nil, Object.integer (1)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0), Object.integer (0), Object.nil, Object.integer (1)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1024)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (1024), Object.integer (512), Object.truth, Object.integer (0)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1024))]], Object.integer (1024), Object.integer (0), Object.nil, Object.integer (1)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (0), Object.integer (512), Object.nil, Object.integer (1)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (256)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (256), Object.integer (512), Object.nil, Object.integer (1)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1024)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (1024), Object.integer (1024), Object.nil, Object.integer (1)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (9223372036854776832)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (9223372036854776832), Object.integer (512), Object.truth, Object.integer (0)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (0), Object.integer (512), Object.nil, Object.integer (1)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1024)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (512))]], Object.integer (1024), Object.integer (0), Object.nil, Object.integer (1)),
  (Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1024)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))), Object.integer (1024), Object.integer (512), Object.truth, Object.integer (0)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1024)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))], Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1024)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (0), Object.integer (0), Object.nil, Object.integer (1)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1024))]], Object.integer (0), Object.integer (0), Object.nil, Object.integer (1)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1024)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (0))]], Object.integer (0), Object.integer (0), Object.nil, Object.integer (1)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (18446744073709552640)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (0), Object.integer (0), Object.nil, Object.integer (1)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1024)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (66048))]], Object.integer (0), Object.integer (0), Object.nil, Object.integer (1)),
  (Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.rational (Rat.divInt (1) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (0), Object.integer (0), Object.nil, Object.integer (1))]

def projectionObservations : List (Object × Object × Object × Object) := [
  (Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (256), Object.integer (256), Object.integer (0), Object.integer (0)),
  (Object.integer (512), Object.integer (512), Object.integer (1), Object.integer (0)),
  (Object.integer (1024), Object.integer (1024), Object.integer (0), Object.integer (1)),
  (Object.integer (5120), Object.integer (1024), Object.integer (0), Object.integer (1)),
  (Object.integer (66048), Object.integer (512), Object.integer (1), Object.integer (0)),
  (Object.integer (-1), Object.integer (4095), Object.integer (1), Object.integer (1)),
  (Object.rational (Rat.divInt (1) 2), Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.cons (Object.integer (1)) (Object.integer (2)), Object.integer (0), Object.integer (0), Object.integer (0))]

def readObservations : List (Object × Object × Object) := [
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OFF-GUARD"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OFF-GUARD"⟩).get (by decide)))) (Object.integer (7))]], Object.integer (7)),
  (Object.integer (-1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (-1))) (Object.integer (7))]], Object.integer (7)),
  (Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))]) (Object.integer (7))]], Object.integer (7)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OFF-GUARD"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1024)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (0))]

end Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Source
