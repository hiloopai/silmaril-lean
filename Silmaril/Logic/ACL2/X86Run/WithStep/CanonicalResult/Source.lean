-- Generated from the pinned 64-bit canonical-result fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult.Source

open Standard Translated

def finishFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩]
def finish : Raw :=
  .ite
    (.call ⟨"X86ISA", "CANONICAL-ADDRESS-P$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "LIN-ADDR"⟩]))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "LIN-ADDR"⟩,
            .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .quote (.symbol ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩),
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "LIN-ADDR"⟩,
                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]),
        .quote (.cons (.integer (0)) (.symbol ⟨"COMMON-LISP", "NIL"⟩))]))

def canonicalFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩]
def canonical : Raw :=
  .call ⟨"ACL2", "SIGNED-BYTE-P"⟩
    (RawArgs.ofList [
      .quote (.integer (48)),
      .var ⟨"X86ISA", "LIN-ADDR"⟩])

def observations : List (Object × Object) := [
  (Object.integer (-140737488355329), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.integer (-140737488355329)], Object.integer (0)]),
  (Object.integer (-140737488355328), Object.ofList [Object.nil, Object.integer (-140737488355328)]),
  (Object.integer (-140737488355327), Object.ofList [Object.nil, Object.integer (-140737488355327)]),
  (Object.integer (-1), Object.ofList [Object.nil, Object.integer (-1)]),
  (Object.integer (0), Object.ofList [Object.nil, Object.integer (0)]),
  (Object.integer (1), Object.ofList [Object.nil, Object.integer (1)]),
  (Object.integer (140737488355326), Object.ofList [Object.nil, Object.integer (140737488355326)]),
  (Object.integer (140737488355327), Object.ofList [Object.nil, Object.integer (140737488355327)]),
  (Object.integer (140737488355328), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.integer (140737488355328)], Object.integer (0)]),
  (Object.integer (140737488355329), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.integer (140737488355329)], Object.integer (0)]),
  (Object.integer (-9223372036854775808), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.integer (-9223372036854775808)], Object.integer (0)]),
  (Object.integer (9223372036854775807), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.integer (9223372036854775807)], Object.integer (0)]),
  (Object.rational (Rat.divInt (1) 2), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.rational (Rat.divInt (1) 2)], Object.integer (0)]),
  (Object.rational (Rat.divInt (-1) 2), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.rational (Rat.divInt (-1) 2)], Object.integer (0)]),
  (Object.ofParts (Rat.ofInt (1)) (Rat.ofInt (2)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.ofParts (Rat.ofInt (1)) (Rat.ofInt (2))], Object.integer (0)]),
  (Object.nil, Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.nil], Object.integer (0)]),
  (Object.truth, Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.truth], Object.integer (0)]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide))], Object.integer (0)]),
  (Object.cons (Object.integer (1)) (Object.integer (2)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.cons (Object.integer (1)) (Object.integer (2))], Object.integer (0)]),
  (Object.string [97, 100, 100, 114, 101, 115, 115], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide)), Object.string [97, 100, 100, 114, 101, 115, 115]], Object.integer (0)])]

end Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult.Source
