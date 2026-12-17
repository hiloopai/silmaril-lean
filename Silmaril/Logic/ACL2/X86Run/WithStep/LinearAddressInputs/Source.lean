-- Generated from the pinned linear address inputs fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs.Source

open Standard Translated

def translationPrefixFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "X86"⟩]
def translationPrefix : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "NOT"⟩
      (RawArgs.ofList [
        .call ⟨"X86ISA", "APP-VIEW"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "X86"⟩])]))
    (.lambda [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "R-W-X"⟩]
      (.lambda [⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
        (.call ⟨"ACL2", "C3-TRANSLATION-CONTINUATION"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "LIN-ADDR"⟩,
            .var ⟨"X86ISA", "R-W-X"⟩,
            .var ⟨"X86ISA", "X86"⟩]))
        (RawArgs.ofList [
          .ite
            (.call ⟨"ACL2", "MEMBER-EQUAL"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "R-W-X"⟩,
                .quote (.cons (.symbol ⟨"KEYWORD", "R"⟩) (.cons (.symbol ⟨"KEYWORD", "W"⟩) (.cons (.symbol ⟨"KEYWORD", "X"⟩) (.symbol ⟨"COMMON-LISP", "NIL"⟩))))]))
            (.var ⟨"X86ISA", "R-W-X"⟩)
            (.quote (.symbol ⟨"KEYWORD", "R"⟩)),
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
        .var ⟨"X86ISA", "X86"⟩,
        .var ⟨"X86ISA", "R-W-X"⟩]))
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

def memberFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "LST"⟩]
def member : Raw :=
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

def observations : List (Object × Object × Object × Object) := [
  (Object.integer (19), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (19), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.integer (-17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (-17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.integer (9), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (9), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.integer (9), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OTHER"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (9), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.integer (9), Object.symbol ((Symbol.ofName? ⟨"ACL2", "W"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (9), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.integer (9), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (9), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.integer (140737488355327), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (140737488355327), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.integer (140737488355328), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (-140737488355328), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.integer (-140737488355328), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (-140737488355328), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.integer (-140737488355329), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (140737488355327), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.integer (281474976710661), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (5), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]),
  (Object.rational (Rat.divInt (3) 2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.ofList [Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))]),
  (Object.integer (-1), Object.nil, Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.ofList [Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))]),
  (Object.integer (4), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.nil, Object.ofList [Object.truth, Object.integer (0), Object.nil]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ACCESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MALFORMED"⟩).get (by decide)), Object.ofList [Object.truth, Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MALFORMED"⟩).get (by decide))]),
  (Object.integer (4), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.integer (0))]], Object.ofList [Object.truth, Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.integer (0))]]])]

def memberCases : List (Object × Object × Object) := [
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))]),
  (Object.symbol ((Symbol.ofName? ⟨"ACL2", "W"⟩).get (by decide)), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))], Object.nil),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.nil),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ATOMIC"⟩).get (by decide)), Object.nil)]

end Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs.Source
