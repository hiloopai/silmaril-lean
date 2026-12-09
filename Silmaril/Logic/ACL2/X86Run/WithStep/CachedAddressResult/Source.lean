-- Generated from the pinned cached-address result fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Source

open Standard Translated

def resultFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "TLB-ENTRY"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩]
def result : Raw :=
  .ite
    (.var ⟨"X86ISA", "TLB-ENTRY"⟩)
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .call ⟨"ACL2", "LOGAPP"⟩
              (RawArgs.ofList [
                .quote (.integer (12)),
                .var ⟨"X86ISA", "LIN-ADDR"⟩,
                .var ⟨"X86ISA", "TLB-ENTRY"⟩]),
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "X86"⟩,
                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
    (.var ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩)

def observations : List (Object × Object × Object × Object × Object) := [
  (Object.integer (0), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide))),
  (Object.integer (-1), Object.nil, Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "STATE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "MISS"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "MISS"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))),
  (Object.integer (17), Object.nil, Object.nil, Object.nil, Object.nil),
  (Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.integer (-1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (4095), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.integer (4095), Object.integer (1), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (8191), Object.nil]),
  (Object.integer (4096), Object.integer (1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (4096), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.integer (4097), Object.integer (1099511627775), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "STATE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (4503599627366401), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "STATE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))]),
  (Object.integer (-1), Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.integer (1), Object.integer (-1), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (-4095), Object.nil]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENTRY"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.integer (7), Object.rational (Rat.divInt (3) 2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.nil, Object.ofList [Object.nil, Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.rational (Rat.divInt (3) 2), Object.integer (2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (8192), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.integer (2), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "STATE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (8192), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "STATE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))])]

end Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Source
