-- Generated from the pinned IA32E-LA-TO-PA cache-entry branch.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss.Source

open Standard Translated

def honsAconsFormals : List Name := [⟨"ACL2", "KEY"⟩, ⟨"ACL2", "VAL"⟩, ⟨"ACL2", "ALIST"⟩]
def honsAcons : Raw :=
  .call ⟨"COMMON-LISP", "CONS"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "KEY"⟩,
          .var ⟨"ACL2", "VAL"⟩]),
      .var ⟨"ACL2", "ALIST"⟩])

def missFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "TLB-KEY"⟩, ⟨"X86ISA", "TLB"⟩]
def miss : Raw :=
  .lambda [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "TLB-KEY"⟩, ⟨"X86ISA", "TLB"⟩]
    (.lambda [⟨"X86ISA", "FLG"⟩, ⟨"X86ISA", "PHYS-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "TLB-KEY"⟩, ⟨"X86ISA", "TLB"⟩]
      (.ite
        (.var ⟨"X86ISA", "FLG"⟩)
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "FLG"⟩,
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "PHYS-ADDR"⟩,
                .call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "X86"⟩,
                    .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
        (.lambda [⟨"X86ISA", "PPN"⟩, ⟨"X86ISA", "FLG"⟩, ⟨"X86ISA", "PHYS-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "TLB"⟩, ⟨"X86ISA", "TLB-KEY"⟩]
          (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "PHYS-ADDR"⟩, ⟨"X86ISA", "FLG"⟩]
            (.call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "FLG"⟩,
                .call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "PHYS-ADDR"⟩,
                    .call ⟨"COMMON-LISP", "CONS"⟩
                      (RawArgs.ofList [
                        .var ⟨"X86ISA", "X86"⟩,
                        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
            (RawArgs.ofList [
              .call ⟨"X86ISA", "!TLB"⟩
                (RawArgs.ofList [
                  .call ⟨"ACL2", "HONS-ACONS"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "TLB-KEY"⟩,
                      .var ⟨"X86ISA", "PPN"⟩,
                      .var ⟨"X86ISA", "TLB"⟩]),
                  .var ⟨"X86ISA", "X86"⟩]),
              .var ⟨"X86ISA", "PHYS-ADDR"⟩,
              .var ⟨"X86ISA", "FLG"⟩]))
          (RawArgs.ofList [
            .call ⟨"ACL2", "LOGTAIL$INLINE"⟩
              (RawArgs.ofList [
                .quote (.integer (12)),
                .var ⟨"X86ISA", "PHYS-ADDR"⟩]),
            .var ⟨"X86ISA", "FLG"⟩,
            .var ⟨"X86ISA", "PHYS-ADDR"⟩,
            .var ⟨"X86ISA", "X86"⟩,
            .var ⟨"X86ISA", "TLB"⟩,
            .var ⟨"X86ISA", "TLB-KEY"⟩])))
      (RawArgs.ofList [
        .call ⟨"ACL2", "MV-NTH"⟩
          (RawArgs.ofList [
            .quote (.integer (0)),
            .var ⟨"ACL2", "MV"⟩]),
        .call ⟨"ACL2", "MV-NTH"⟩
          (RawArgs.ofList [
            .quote (.integer (1)),
            .var ⟨"ACL2", "MV"⟩]),
        .call ⟨"ACL2", "MV-NTH"⟩
          (RawArgs.ofList [
            .quote (.integer (2)),
            .var ⟨"ACL2", "MV"⟩]),
        .var ⟨"X86ISA", "TLB-KEY"⟩,
        .var ⟨"X86ISA", "TLB"⟩]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "IA32E-LA-TO-PA-WITHOUT-TLB"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "LIN-ADDR"⟩,
          .var ⟨"X86ISA", "R-W-X"⟩,
          .var ⟨"X86ISA", "X86"⟩]),
      .var ⟨"X86ISA", "TLB-KEY"⟩,
      .var ⟨"X86ISA", "TLB"⟩])

def entryFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "TLB-KEY"⟩, ⟨"X86ISA", "TLB"⟩, ⟨"X86ISA", "TLB-ENTRY"⟩]
def entry : Raw :=
  .ite (.var ⟨"X86ISA", "TLB-ENTRY"⟩) (.call ⟨"COMMON-LISP", "CONS"⟩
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
              .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])])) miss

def observations : List (Object × Object × Object × Object × Object × Object × Object × Object) := [
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide)), Object.integer (7), Object.cons (Object.cons (Object.integer (5)) (Object.integer (2))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))), Object.nil, Object.ofList [Object.nil, Object.integer (8199), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEW"⟩).get (by decide))], Object.ofList [Object.nil, Object.integer (8199), Object.cons (Object.cons (Object.cons (Object.integer (7)) (Object.integer (2))) (Object.cons (Object.cons (Object.integer (5)) (Object.integer (2))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEW"⟩).get (by decide)))]),
  (Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide)), Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil, Object.ofList [Object.nil, Object.integer (-1), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "NEW"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))], Object.ofList [Object.nil, Object.integer (-1), Object.cons (Object.cons (Object.cons (Object.integer (7)) (Object.integer (-1))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))) (Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "NEW"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))))]),
  (Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "KEY"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil, Object.ofList [Object.nil, Object.integer (4096), Object.nil], Object.ofList [Object.nil, Object.integer (4096), Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "KEY"⟩).get (by decide))) (Object.integer (1))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide)), Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil, Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide)), Object.integer (8199), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEW"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide)), Object.integer (8199), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEW"⟩).get (by decide))]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide)), Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil, Object.ofList [Object.integer (0), Object.integer (8199), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEW"⟩).get (by decide))], Object.ofList [Object.integer (0), Object.integer (8199), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEW"⟩).get (by decide))]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LINEAR"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide)), Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil, Object.ofList [Object.nil, Object.rational (Rat.divInt (3) 2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEW"⟩).get (by decide))], Object.ofList [Object.nil, Object.rational (Rat.divInt (3) 2), Object.cons (Object.cons (Object.cons (Object.integer (7)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEW"⟩).get (by decide)))]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide)), Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil, Object.cons (Object.nil) (Object.cons (Object.integer (4096)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide)))), Object.ofList [Object.nil, Object.integer (4096), Object.ofList [Object.cons (Object.cons (Object.integer (7)) (Object.integer (1))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide)), Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil, Object.nil, Object.ofList [Object.nil, Object.nil, Object.ofList [Object.cons (Object.cons (Object.integer (7)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide)), Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ATOMIC"⟩).get (by decide)), Object.ofList [Object.nil, Object.nil, Object.ofList [Object.cons (Object.cons (Object.integer (7)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide)), Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.integer (0), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide)), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEW"⟩).get (by decide))], Object.ofList [Object.nil, Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide))]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide)), Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.integer (2), Object.ofList [Object.nil, Object.integer (4096), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "NEW"⟩).get (by decide))], Object.ofList [Object.nil, Object.integer (8209), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OLD"⟩).get (by decide))])]

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss.Source
