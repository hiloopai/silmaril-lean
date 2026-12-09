-- Generated from the pinned logical READ-*IP fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Source

open Standard Translated

def readName : Name := ⟨"X86ISA", "READ-*IP$INLINE"⟩
def readFormals : List Name := [⟨"X86ISA", "PROC-MODE"⟩, ⟨"X86ISA", "X86"⟩]
def read : Raw :=
  .lambda [⟨"X86ISA", "*IP"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "PROC-MODE"⟩]
    (.ite
      (.call ⟨"COMMON-LISP", "EQL"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "PROC-MODE"⟩,
          .quote (.integer (0))]))
      (.var ⟨"X86ISA", "*IP"⟩)
      (.ite
        (.call ⟨"COMMON-LISP", "EQL"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "PROC-MODE"⟩,
            .quote (.integer (1))]))
        (.lambda [⟨"X86ISA", "CS-ATTR"⟩, ⟨"X86ISA", "*IP"⟩]
          (.lambda [⟨"X86ISA", "CS.D"⟩, ⟨"X86ISA", "*IP"⟩]
            (.ite
              (.call ⟨"COMMON-LISP", "="⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "CS.D"⟩,
                  .quote (.integer (1))]))
              (.call ⟨"X86ISA", "N32$INLINE"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "*IP"⟩]))
              (.call ⟨"X86ISA", "N16$INLINE"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "*IP"⟩])))
            (RawArgs.ofList [
              .call ⟨"X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->D$INLINE"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "CS-ATTR"⟩]),
              .var ⟨"X86ISA", "*IP"⟩]))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "SEG-HIDDEN-ATTRI"⟩
              (RawArgs.ofList [
                .quote (.integer (1)),
                .var ⟨"X86ISA", "X86"⟩]),
            .var ⟨"X86ISA", "*IP"⟩]))
        (.quote (.integer (0)))))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "RIP"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "X86"⟩]),
      .var ⟨"X86ISA", "X86"⟩,
      .var ⟨"X86ISA", "PROC-MODE"⟩])

def n16Name : Name := ⟨"X86ISA", "N16$INLINE"⟩
def n16Formals : List Name := [⟨"ACL2", "X"⟩]
def n16 : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (16)),
      .var ⟨"ACL2", "X"⟩])

def n32Name : Name := ⟨"X86ISA", "N32$INLINE"⟩
def n32Formals : List Name := [⟨"ACL2", "X"⟩]
def n32 : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (32)),
      .var ⟨"ACL2", "X"⟩])

def observations : List (Object × Object × Object × Object × Object) := [
  (Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-140737488355328))]], Object.integer (-140737488355328), Object.integer (0), Object.integer (-140737488355328)),
  (Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (140737488355327))]], Object.integer (140737488355327), Object.integer (0), Object.integer (140737488355327)),
  (Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (-1), Object.integer (512), Object.integer (-1)),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-140737488355328)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (-140737488355328), Object.integer (1024), Object.integer (0)),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (140737488355327)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (140737488355327), Object.integer (512), Object.integer (65535)),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (-1), Object.integer (512), Object.integer (65535)),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (-1), Object.integer (1024), Object.integer (4294967295)),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (4886718345)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (4886718345), Object.integer (1024), Object.integer (591751049)),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (4886718345))]], Object.integer (4886718345), Object.integer (0), Object.integer (26505)),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (2))) (Object.integer (1024))]], Object.integer (-1), Object.integer (0), Object.integer (65535)),
  (Object.integer (1), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))), Object.integer (-1), Object.integer (1024), Object.integer (4294967295)),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))], Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (512))]], Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1))]], Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-140737488355329)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (140737488355328)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.rational (Rat.divInt (1) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (66560))]], Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (1), Object.nil, Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (2), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (-1), Object.integer (1024), Object.integer (0)),
  (Object.integer (-1), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (-1), Object.integer (1024), Object.integer (0)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (-1), Object.integer (1024), Object.integer (0)),
  (Object.rational (Rat.divInt (1) 2), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (-1), Object.integer (1024), Object.integer (0)),
  (Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))) (Object.integer (1))) (Object.integer (1024))]], Object.integer (-1), Object.integer (1024), Object.integer (0))]

def widthObservations : List (Object × Object × Object) := [
  (Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (65535), Object.integer (65535), Object.integer (65535)),
  (Object.integer (65536), Object.integer (0), Object.integer (65536)),
  (Object.integer (4294967295), Object.integer (65535), Object.integer (4294967295)),
  (Object.integer (4294967296), Object.integer (0), Object.integer (0)),
  (Object.integer (-140737488355328), Object.integer (0), Object.integer (0)),
  (Object.integer (140737488355327), Object.integer (65535), Object.integer (4294967295)),
  (Object.integer (-1), Object.integer (65535), Object.integer (4294967295)),
  (Object.integer (-4294967297), Object.integer (65535), Object.integer (4294967295)),
  (Object.rational (Rat.divInt (1) 2), Object.integer (0), Object.integer (0)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0), Object.integer (0)),
  (Object.cons (Object.integer (1)) (Object.integer (2)), Object.integer (0), Object.integer (0))]

end Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Source
