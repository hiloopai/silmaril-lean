-- Generated from the pinned RIP reader and fix fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Rip.Source

open Standard Translated

def readName : Name := ⟨"X86ISA", "RIP"⟩
def readFormals : List Name := [⟨"X86ISA", "X86"⟩]
def read : Raw :=
  .call ⟨"X86ISA", "RIP$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def readAName : Name := ⟨"X86ISA", "RIP$A"⟩
def readAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def readA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "RIP"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def logextName : Name := ⟨"ACL2", "LOGEXT"⟩
def logextFormals : List Name := [⟨"ACL2", "SIZE"⟩, ⟨"ACL2", "I"⟩]
def logext : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"ACL2", "I"⟩, ⟨"ACL2", "SIZE"⟩]
    (.lambda [⟨"ACL2", "SIZE-1"⟩, ⟨"ACL2", "I"⟩]
      (.call ⟨"ACL2", "LOGAPP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "SIZE-1"⟩,
          .var ⟨"ACL2", "I"⟩,
          .ite
            (.call ⟨"COMMON-LISP", "LOGBITP"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "SIZE-1"⟩,
                .var ⟨"ACL2", "I"⟩]))
            (.quote (.integer (-1)))
            (.quote (.integer (0)))]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "BINARY-+"⟩
          (RawArgs.ofList [
            .quote (.integer (-1)),
            .var ⟨"ACL2", "SIZE"⟩]),
        .var ⟨"ACL2", "I"⟩]))
    (RawArgs.ofList [
      .quote (.symbol ⟨"ACL2", "LOGEXT"⟩),
      .var ⟨"ACL2", "I"⟩,
      .var ⟨"ACL2", "SIZE"⟩])

def logappName : Name := ⟨"ACL2", "LOGAPP"⟩
def logappFormals : List Name := [⟨"ACL2", "SIZE"⟩, ⟨"ACL2", "I"⟩, ⟨"ACL2", "J"⟩]
def logapp : Raw :=
  .lambda [⟨"ACL2", "J"⟩, ⟨"ACL2", "I"⟩, ⟨"ACL2", "SIZE"⟩]
    (.call ⟨"ACL2", "BINARY-+"⟩
      (RawArgs.ofList [
        .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "SIZE"⟩,
            .var ⟨"ACL2", "I"⟩]),
        .call ⟨"ACL2", "BINARY-*"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "J"⟩,
            .call ⟨"ACL2", "EXPT2$INLINE"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "SIZE"⟩])])]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "IFIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "J"⟩]),
      .var ⟨"ACL2", "I"⟩,
      .var ⟨"ACL2", "SIZE"⟩])

def ifixName : Name := ⟨"ACL2", "IFIX"⟩
def ifixFormals : List Name := [⟨"ACL2", "X"⟩]
def ifix : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "INTEGERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.var ⟨"ACL2", "X"⟩)
    (.quote (.integer (0)))

def fixFormals : List Name := [⟨"ACL2", "X"⟩]
def fixCase : Raw :=
  .call ⟨"ACL2", "LOGEXT"⟩
    (RawArgs.ofList [
      .quote (.integer (48)),
      .call ⟨"ACL2", "IFIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def readObservations : List (Object × Object) := [
  (Object.nil, Object.integer (0)),
  (Object.integer (7), Object.integer (0)),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-140737488355328))]], Object.integer (-140737488355328)),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (140737488355327))]], Object.integer (140737488355327)),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-140737488355329))]], Object.integer (0)),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (140737488355328))]], Object.integer (0)),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.rational (Rat.divInt (1) 2))]], Object.integer (0)),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (0))]], Object.integer (0)),
  (Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))]) (Object.integer (-140737488355328))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.integer (-140737488355328))]

def fixObservations : List (Object × Object × Object) := [
  (Object.integer (-140737488355328), Object.integer (-140737488355328), Object.integer (-140737488355328)),
  (Object.integer (140737488355327), Object.integer (140737488355327), Object.integer (140737488355327)),
  (Object.integer (-140737488355329), Object.integer (140737488355327), Object.integer (140737488355327)),
  (Object.integer (140737488355328), Object.integer (-140737488355328), Object.integer (-140737488355328)),
  (Object.integer (281474976710656), Object.integer (0), Object.integer (0)),
  (Object.integer (-281474976710656), Object.integer (0), Object.integer (0)),
  (Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (-1), Object.integer (-1), Object.integer (-1)),
  (Object.rational (Rat.divInt (1) 2), Object.integer (0), Object.integer (0)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (0), Object.integer (0)),
  (Object.cons (Object.integer (1)) (Object.integer (2)), Object.integer (0), Object.integer (0))]

end Silmaril.Logic.ACL2.X86Run.Status.Rip.Source
