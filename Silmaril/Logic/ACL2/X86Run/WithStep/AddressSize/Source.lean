-- Generated from the pinned logical address-size fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Source

open Standard Translated

def selectName : Name := ⟨"X86ISA", "SELECT-ADDRESS-SIZE$INLINE"⟩
def selectFormals : List Name := [⟨"X86ISA", "PROC-MODE"⟩, ⟨"X86ISA", "P4?"⟩, ⟨"X86ISA", "X86"⟩]
def select : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "EQL"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "PROC-MODE"⟩,
        .quote (.integer (0))]))
    (.ite
      (.var ⟨"X86ISA", "P4?"⟩)
      (.quote (.integer (4)))
      (.quote (.integer (8))))
    (.lambda [⟨"X86ISA", "CS-ATTR"⟩, ⟨"X86ISA", "P4?"⟩]
      (.lambda [⟨"X86ISA", "CS.D"⟩, ⟨"X86ISA", "P4?"⟩]
        (.ite
          (.call ⟨"COMMON-LISP", "="⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "CS.D"⟩,
              .quote (.integer (1))]))
          (.ite
            (.var ⟨"X86ISA", "P4?"⟩)
            (.quote (.integer (2)))
            (.quote (.integer (4))))
          (.ite
            (.var ⟨"X86ISA", "P4?"⟩)
            (.quote (.integer (4)))
            (.quote (.integer (2)))))
        (RawArgs.ofList [
          .call ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->D$INLINE"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "CS-ATTR"⟩]),
          .var ⟨"X86ISA", "P4?"⟩]))
      (RawArgs.ofList [
        .call ⟨"X86ISA", "SEG-HIDDEN-ATTRI"⟩
          (RawArgs.ofList [
            .quote (.integer (1)),
            .var ⟨"X86ISA", "X86"⟩]),
        .var ⟨"X86ISA", "P4?"⟩]))

def segmentAttributeName : Name := ⟨"X86ISA", "SEG-HIDDEN-ATTRI"⟩
def segmentAttributeFormals : List Name := [⟨"ACL2", "I"⟩, ⟨"X86ISA", "X86"⟩]
def segmentAttribute : Raw :=
  .call ⟨"X86ISA", "SEG-HIDDEN-ATTRI$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "I"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def segmentAttributeAName : Name := ⟨"X86ISA", "SEG-HIDDEN-ATTRI$A"⟩
def segmentAttributeAFormals : List Name := [⟨"RSTOBJ2", "IDX"⟩, ⟨"X86ISA", "X86$A"⟩]
def segmentAttributeA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩),
      .var ⟨"RSTOBJ2", "IDX"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def descriptorDName : Name := ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->D$INLINE"⟩
def descriptorDFormals : List Name := [⟨"ACL2", "X"⟩]
def descriptorD : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (10))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def descriptorFixName : Name := ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS-FIX"⟩
def descriptorFixFormals : List Name := [⟨"ACL2", "X"⟩]
def descriptorFix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (16)),
      .var ⟨"ACL2", "X"⟩])

def numericEqualName : Name := ⟨"COMMON-LISP", "="⟩
def numericEqualFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def numericEqual : Raw :=
  .call ⟨"COMMON-LISP", "EQUAL"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩,
      .var ⟨"ACL2", "Y"⟩])

def observations : List (Object × Object × Object × Object × Object × Object) := [
  (Object.integer (0), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0), Object.integer (0), Object.integer (8)),
  (Object.integer (0), Object.truth, Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (1024), Object.integer (1), Object.integer (4)),
  (Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0), Object.integer (0), Object.integer (4)),
  (Object.integer (1), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (512), Object.integer (0), Object.integer (2)),
  (Object.integer (1), Object.truth, Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (512), Object.integer (0), Object.integer (4)),
  (Object.integer (1), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (1024), Object.integer (1), Object.integer (4)),
  (Object.integer (1), Object.truth, Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (1024), Object.integer (1), Object.integer (2)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (1024), Object.integer (1), Object.integer (4)),
  (Object.rational (Rat.divInt (1) 2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TRUTHY"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (1024), Object.integer (1), Object.integer (2)),
  (Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (512), Object.integer (0), Object.integer (4)),
  (Object.integer (-1), Object.nil, Object.nil, Object.integer (0), Object.integer (0), Object.integer (2)),
  (Object.integer (1), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1024))]], Object.integer (0), Object.integer (0), Object.integer (2)),
  (Object.integer (1), Object.nil, Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))), Object.integer (1024), Object.integer (1), Object.integer (4)),
  (Object.integer (1), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))], Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (0), Object.integer (0), Object.integer (2)),
  (Object.integer (1), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (66560))]], Object.integer (0), Object.integer (0), Object.integer (2)),
  (Object.integer (1), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.rational (Rat.divInt (1) 2))]], Object.integer (0), Object.integer (0), Object.integer (2)),
  (Object.integer (1), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (0))]], Object.integer (0), Object.integer (0), Object.integer (2))]

def projectionObservations : List (Object × Object) := [
  (Object.integer (0), Object.integer (0)),
  (Object.integer (512), Object.integer (0)),
  (Object.integer (1024), Object.integer (1)),
  (Object.integer (2048), Object.integer (0)),
  (Object.integer (66560), Object.integer (1)),
  (Object.integer (-1), Object.integer (1)),
  (Object.rational (Rat.divInt (1) 2), Object.integer (0)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0)),
  (Object.cons (Object.integer (1)) (Object.integer (2)), Object.integer (0))]

end Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Source
