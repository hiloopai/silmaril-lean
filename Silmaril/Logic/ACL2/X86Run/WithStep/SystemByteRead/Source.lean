-- Generated from the pinned system-view byte-read fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead.Source

open Standard Translated

def lasFormals : List Name := [⟨"ACL2", "N"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "X86"⟩]
def las : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "N"⟩]
    (.ite
      (.call ⟨"ACL2", "ZP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "N"⟩]))
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
          .call ⟨"COMMON-LISP", "CONS"⟩
            (RawArgs.ofList [
              .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
              .call ⟨"COMMON-LISP", "CONS"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "X86"⟩,
                  .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
      (.ite
        (.call ⟨"X86ISA", "CANONICAL-ADDRESS-P$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "LIN-ADDR"⟩]))
        (.lambda [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"ACL2", "N"⟩]
          (.lambda [⟨"X86ISA", "FLG"⟩, ⟨"X86ISA", "P-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"ACL2", "N"⟩]
            (.ite
              (.var ⟨"X86ISA", "FLG"⟩)
              (.call ⟨"COMMON-LISP", "CONS"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "FLG"⟩,
                  .call ⟨"COMMON-LISP", "CONS"⟩
                    (RawArgs.ofList [
                      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
                      .call ⟨"COMMON-LISP", "CONS"⟩
                        (RawArgs.ofList [
                          .var ⟨"X86ISA", "X86"⟩,
                          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
              (.lambda [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "P-ADDR"⟩]
                (.lambda [⟨"X86ISA", "FLG"⟩, ⟨"X86ISA", "P-ADDRS"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ADDR"⟩]
                  (.call ⟨"COMMON-LISP", "CONS"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "FLG"⟩,
                      .call ⟨"COMMON-LISP", "CONS"⟩
                        (RawArgs.ofList [
                          .ite
                            (.var ⟨"X86ISA", "FLG"⟩)
                            (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
                            (.call ⟨"COMMON-LISP", "CONS"⟩
                              (RawArgs.ofList [
                                .var ⟨"X86ISA", "P-ADDR"⟩,
                                .var ⟨"X86ISA", "P-ADDRS"⟩])),
                          .call ⟨"COMMON-LISP", "CONS"⟩
                            (RawArgs.ofList [
                              .var ⟨"X86ISA", "X86"⟩,
                              .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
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
                    .var ⟨"X86ISA", "P-ADDR"⟩]))
                (RawArgs.ofList [
                  .call ⟨"X86ISA", "LAS-TO-PAS"⟩
                    (RawArgs.ofList [
                      .call ⟨"ACL2", "BINARY-+"⟩
                        (RawArgs.ofList [
                          .quote (.integer (-1)),
                          .var ⟨"ACL2", "N"⟩]),
                      .call ⟨"ACL2", "BINARY-+"⟩
                        (RawArgs.ofList [
                          .quote (.integer (1)),
                          .var ⟨"X86ISA", "LIN-ADDR"⟩]),
                      .var ⟨"X86ISA", "R-W-X"⟩,
                      .var ⟨"X86ISA", "X86"⟩]),
                  .var ⟨"X86ISA", "P-ADDR"⟩])))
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
              .var ⟨"X86ISA", "R-W-X"⟩,
              .var ⟨"X86ISA", "LIN-ADDR"⟩,
              .var ⟨"ACL2", "N"⟩]))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "IA32E-LA-TO-PA"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "LIN-ADDR"⟩,
                .var ⟨"X86ISA", "R-W-X"⟩,
                .var ⟨"X86ISA", "X86"⟩]),
            .var ⟨"X86ISA", "R-W-X"⟩,
            .var ⟨"X86ISA", "LIN-ADDR"⟩,
            .var ⟨"ACL2", "N"⟩]))
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .quote (.symbol ⟨"COMMON-LISP", "T"⟩),
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
                .call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "X86"⟩,
                    .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "LAS-TO-PAS"⟩),
      .var ⟨"X86ISA", "R-W-X"⟩,
      .var ⟨"X86ISA", "LIN-ADDR"⟩,
      .var ⟨"X86ISA", "X86"⟩,
      .var ⟨"ACL2", "N"⟩])

def systemFormals : List Name := [⟨"ACL2", "N"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "R-X"⟩, ⟨"X86ISA", "X86"⟩]
def system : Raw :=
  .lambda [⟨"ACL2", "MV"⟩]
    (.lambda [⟨"X86ISA", "FLG"⟩, ⟨"X86ISA", "P-ADDRS"⟩, ⟨"X86ISA", "X86"⟩]
      (.ite
        (.var ⟨"X86ISA", "FLG"⟩)
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "FLG"⟩,
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .quote (.integer (0)),
                .call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "X86"⟩,
                    .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
        (.lambda [⟨"X86ISA", "VAL"⟩, ⟨"X86ISA", "X86"⟩]
          (.call ⟨"COMMON-LISP", "CONS"⟩
            (RawArgs.ofList [
              .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
              .call ⟨"COMMON-LISP", "CONS"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "VAL"⟩,
                  .call ⟨"COMMON-LISP", "CONS"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "X86"⟩,
                      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "READ-FROM-PHYSICAL-MEMORY"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "P-ADDRS"⟩,
                .var ⟨"X86ISA", "X86"⟩]),
            .var ⟨"X86ISA", "X86"⟩])))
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
            .var ⟨"ACL2", "MV"⟩])]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "LAS-TO-PAS"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "N"⟩,
          .var ⟨"X86ISA", "ADDR"⟩,
          .var ⟨"X86ISA", "R-X"⟩,
          .var ⟨"X86ISA", "X86"⟩])])

def observations : List (Object × Object × Object × Object × Object × Object) := [
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (123), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.ofList [Object.nil, Object.ofList [Object.integer (123)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.ofList [Object.nil, Object.ofList [Object.ofList [Object.integer (123)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.nil, Object.ofList [Object.nil, Object.integer (0), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "CHANGED"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))], Object.ofList [Object.nil, Object.ofList [Object.integer (0)], Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "CHANGED"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))], Object.ofList [Object.nil, Object.ofList [Object.ofList [Object.integer (0)], Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "CHANGED"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))], Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "CHANGED"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide)), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide)), Object.integer (999), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide)), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide)), Object.ofList [Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "IGNORED"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.ofList [Object.integer (0), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.ofList [Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide)), Object.cons (Object.nil) (Object.cons (Object.integer (55)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide)))), Object.ofList [Object.nil, Object.ofList [Object.integer (55)], Object.nil], Object.ofList [Object.nil, Object.ofList [Object.ofList [Object.integer (55)], Object.nil], Object.nil]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ACCESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TRANSLATION"⟩).get (by decide)), Object.ofList [Object.nil, Object.ofList [Object.nil], Object.nil], Object.ofList [Object.nil, Object.ofList [Object.ofList [Object.nil], Object.nil], Object.nil]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ACCESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide)), Object.nil, Object.ofList [Object.nil, Object.ofList [Object.nil], Object.nil], Object.ofList [Object.nil, Object.ofList [Object.ofList [Object.nil], Object.nil], Object.nil]),
  (Object.integer (-140737488355328), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.ofList [Object.nil, Object.ofList [Object.integer (-1)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.ofList [Object.nil, Object.ofList [Object.ofList [Object.integer (-1)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))]),
  (Object.integer (140737488355327), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide)), Object.ofList [Object.nil, Object.rational (Rat.divInt (5) 2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.ofList [Object.nil, Object.ofList [Object.rational (Rat.divInt (5) 2)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.ofList [Object.nil, Object.ofList [Object.ofList [Object.rational (Rat.divInt (5) 2)], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "AFTER"⟩).get (by decide))]),
  (Object.integer (140737488355328), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (55), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide))], Object.ofList [Object.truth, Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide))], Object.ofList [Object.truth, Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide))]),
  (Object.integer (-140737488355329), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (55), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide))], Object.ofList [Object.truth, Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide))], Object.ofList [Object.truth, Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide))]),
  (Object.rational (Rat.divInt (1) 2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide)), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide)), Object.integer (55), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide))], Object.ofList [Object.truth, Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide))], Object.ofList [Object.truth, Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BEFORE"⟩).get (by decide))]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LINEAR"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ACCESS"⟩).get (by decide)), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "BEFORE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.ofList [Object.nil, Object.integer (55), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNUSED"⟩).get (by decide))], Object.ofList [Object.truth, Object.nil, Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "BEFORE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))], Object.ofList [Object.truth, Object.integer (0), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "BEFORE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))])]

end Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead.Source
