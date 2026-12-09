-- Generated from the certified ACL2 8.7 logical PML4 walk and marking-view binder.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Source

open Standard Translated

def preludeFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "BASE-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
def prelude : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "NOT"⟩
      (RawArgs.ofList [
        .call ⟨"X86ISA", "APP-VIEW"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "X86"⟩])]))
    (.lambda [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "BASE-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
      (.lambda [⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
        (.lambda [⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
          (.call ⟨"ACL2", "PML4-AFTER-MARKING"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "LIN-ADDR"⟩,
              .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
              .var ⟨"X86ISA", "ENTRY"⟩,
              .call ⟨"X86ISA", "MARKING-VIEW"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "X86"⟩])]))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "RM-LOW-64"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                .var ⟨"X86ISA", "X86"⟩]),
            .var ⟨"X86ISA", "LIN-ADDR"⟩,
            .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
            .var ⟨"X86ISA", "X86"⟩]))
        (RawArgs.ofList [
          .call ⟨"X86ISA", "PML4-TABLE-ENTRY-ADDR$INLINE"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "LIN-ADDR"⟩,
              .var ⟨"X86ISA", "BASE-ADDR"⟩]),
          .var ⟨"X86ISA", "LIN-ADDR"⟩,
          .var ⟨"X86ISA", "X86"⟩]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "LOGEXT"⟩
          (RawArgs.ofList [
            .quote (.integer (48)),
            .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
              (RawArgs.ofList [
                .quote (.integer (48)),
                .var ⟨"X86ISA", "LIN-ADDR"⟩])]),
        .call ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩
          (RawArgs.ofList [
            .quote (.integer (0)),
            .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
              (RawArgs.ofList [
                .quote (.integer (52)),
                .var ⟨"X86ISA", "BASE-ADDR"⟩]),
            .quote (.integer (12)),
            .quote (.integer (0))]),
        .var ⟨"X86ISA", "X86"⟩]))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .quote (.symbol ⟨"COMMON-LISP", "T"⟩),
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .quote (.integer (0)),
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "X86"⟩,
                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))

def markingViewFormals : List Name := [⟨"X86ISA", "X86"⟩]
def markingView : Raw :=
  .call ⟨"X86ISA", "MARKING-VIEW$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def markingViewAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def markingViewA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "MARKING-VIEW"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def readMarkingFormals : List Name := [⟨"X86ISA", "X86"⟩]
def readMarking : Raw :=
  .call ⟨"X86ISA", "MARKING-VIEW"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def observations : List (Object × Object) := [
  (Object.nil, Object.truth),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.truth),
  (Object.integer (0), Object.truth),
  (Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "BAD"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKING-VIEW"⟩).get (by decide))]]]], Object.nil),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKING-VIEW"⟩).get (by decide))]) (Object.truth)]], Object.truth),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKING-VIEW"⟩).get (by decide))]) (Object.integer (0))]], Object.truth),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKING-VIEW"⟩).get (by decide))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)))]], Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKING-VIEW"⟩).get (by decide))) (Object.integer (1))]]], Object.truth),
  (Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKING-VIEW"⟩).get (by decide))]]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.nil),
  (Object.ofList [Object.cons (Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKING-VIEW"⟩).get (by decide))]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))], Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKING-VIEW"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKING-VIEW"⟩).get (by decide))]]]], Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKING-VIEW"⟩).get (by decide))]]]], Object.nil),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.truth)]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Source
