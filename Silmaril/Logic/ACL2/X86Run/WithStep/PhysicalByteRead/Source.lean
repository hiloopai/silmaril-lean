-- Generated from the pinned physical-memory fold fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.Source

open Standard Translated

def foldFormals : List Name := [⟨"X86ISA", "P-ADDRS"⟩, ⟨"X86ISA", "X86"⟩]
def fold : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ADDRS"⟩]
    (.ite
      (.call ⟨"COMMON-LISP", "ENDP"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "P-ADDRS"⟩]))
      (.quote (.integer (0)))
      (.lambda [⟨"X86ISA", "ADDR0"⟩, ⟨"X86ISA", "P-ADDRS"⟩, ⟨"X86ISA", "X86"⟩]
        (.lambda [⟨"X86ISA", "BYTE0"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ADDRS"⟩]
          (.lambda [⟨"X86ISA", "REST-BYTES"⟩, ⟨"X86ISA", "BYTE0"⟩]
            (.call ⟨"ACL2", "BINARY-LOGIOR"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "BYTE0"⟩,
                .call ⟨"COMMON-LISP", "ASH"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "REST-BYTES"⟩,
                    .quote (.integer (8))])]))
            (RawArgs.ofList [
              .call ⟨"X86ISA", "READ-FROM-PHYSICAL-MEMORY"⟩
                (RawArgs.ofList [
                  .call ⟨"COMMON-LISP", "CDR"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "P-ADDRS"⟩]),
                  .var ⟨"X86ISA", "X86"⟩]),
              .var ⟨"X86ISA", "BYTE0"⟩]))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "MEMI"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "ADDR0"⟩,
                .var ⟨"X86ISA", "X86"⟩]),
            .var ⟨"X86ISA", "X86"⟩,
            .var ⟨"X86ISA", "P-ADDRS"⟩]))
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "P-ADDRS"⟩]),
          .var ⟨"X86ISA", "P-ADDRS"⟩,
          .var ⟨"X86ISA", "X86"⟩])))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "READ-FROM-PHYSICAL-MEMORY"⟩),
      .var ⟨"X86ISA", "X86"⟩,
      .var ⟨"X86ISA", "P-ADDRS"⟩])

def observations : List (Object × Object × Object) := [
  (Object.nil, Object.nil, Object.integer (0)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (0)),
  (Object.rational (Rat.divInt (2) 3), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "STATE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (0)),
  (Object.ofList [Object.integer (7)], Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (17))]], Object.integer (17)),
  (Object.cons (Object.integer (7)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (255))]], Object.integer (255)),
  (Object.cons (Object.integer (7)) (Object.rational (Rat.divInt (5) 2)), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (123))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (123)),
  (Object.ofList [Object.integer (7)], Object.nil, Object.integer (0)),
  (Object.ofList [Object.integer (7)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (0)),
  (Object.ofList [Object.integer (7)], Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (-1))]], Object.integer (0)),
  (Object.ofList [Object.integer (7)], Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (256))]], Object.integer (0)),
  (Object.ofList [Object.integer (7)], Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.rational (Rat.divInt (17) 3))]], Object.integer (0)),
  (Object.ofList [Object.integer (-4)], Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (80))]], Object.integer (0)),
  (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INDEX"⟩).get (by decide))], Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (80))]], Object.integer (0)),
  (Object.ofList [Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INDEX"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAG"⟩).get (by decide)))], Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (80))]], Object.integer (0))]

end Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.Source
