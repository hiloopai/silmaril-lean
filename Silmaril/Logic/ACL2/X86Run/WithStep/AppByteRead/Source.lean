-- Generated from the pinned application-view byte-read fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead.Source

open Standard Translated

def rbFormals : List Name := [⟨"ACL2", "N"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "R-X"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "C3-SYSTEM-RESULT"⟩]
def rb : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "R-X"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"ACL2", "N"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "C3-SYSTEM-RESULT"⟩]
    (.ite
      (.call ⟨"X86ISA", "APP-VIEW"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "X86"⟩]))
      (.call ⟨"X86ISA", "RB-1"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "N"⟩,
          .var ⟨"X86ISA", "ADDR"⟩,
          .var ⟨"X86ISA", "R-X"⟩,
          .var ⟨"X86ISA", "X86"⟩]))
      (.var ⟨"ACL2", "C3-SYSTEM-RESULT"⟩))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "RB"⟩),
      .var ⟨"X86ISA", "R-X"⟩,
      .var ⟨"X86ISA", "ADDR"⟩,
      .var ⟨"ACL2", "N"⟩,
      .var ⟨"X86ISA", "X86"⟩,
      .var ⟨"ACL2", "C3-SYSTEM-RESULT"⟩])

def rb1Formals : List Name := [⟨"ACL2", "N"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "R-X"⟩, ⟨"X86ISA", "X86"⟩]
def rb1 : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "R-X"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "N"⟩]
    (.ite
      (.call ⟨"ACL2", "ZP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "N"⟩]))
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
          .call ⟨"COMMON-LISP", "CONS"⟩
            (RawArgs.ofList [
              .quote (.integer (0)),
              .call ⟨"COMMON-LISP", "CONS"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "X86"⟩,
                  .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
      (.ite
        (.call ⟨"X86ISA", "CANONICAL-ADDRESS-P$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "ADDR"⟩]))
        (.lambda [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "R-X"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"ACL2", "N"⟩]
          (.lambda [⟨"X86ISA", "FLG0"⟩, ⟨"X86ISA", "BYTE0"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "R-X"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"ACL2", "N"⟩]
            (.ite
              (.var ⟨"X86ISA", "FLG0"⟩)
              (.call ⟨"COMMON-LISP", "CONS"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "FLG0"⟩,
                  .call ⟨"COMMON-LISP", "CONS"⟩
                    (RawArgs.ofList [
                      .quote (.integer (0)),
                      .call ⟨"COMMON-LISP", "CONS"⟩
                        (RawArgs.ofList [
                          .var ⟨"X86ISA", "X86"⟩,
                          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
              (.lambda [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "BYTE0"⟩]
                (.lambda [⟨"X86ISA", "REST-FLG"⟩, ⟨"X86ISA", "REST-BYTES"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BYTE0"⟩]
                  (.call ⟨"COMMON-LISP", "CONS"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "REST-FLG"⟩,
                      .call ⟨"COMMON-LISP", "CONS"⟩
                        (RawArgs.ofList [
                          .call ⟨"ACL2", "BINARY-LOGIOR"⟩
                            (RawArgs.ofList [
                              .var ⟨"X86ISA", "BYTE0"⟩,
                              .call ⟨"COMMON-LISP", "ASH"⟩
                                (RawArgs.ofList [
                                  .var ⟨"X86ISA", "REST-BYTES"⟩,
                                  .quote (.integer (8))])]),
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
                    .var ⟨"X86ISA", "BYTE0"⟩]))
                (RawArgs.ofList [
                  .call ⟨"X86ISA", "RB-1"⟩
                    (RawArgs.ofList [
                      .call ⟨"ACL2", "BINARY-+"⟩
                        (RawArgs.ofList [
                          .quote (.integer (-1)),
                          .var ⟨"ACL2", "N"⟩]),
                      .call ⟨"ACL2", "BINARY-+"⟩
                        (RawArgs.ofList [
                          .quote (.integer (1)),
                          .var ⟨"X86ISA", "ADDR"⟩]),
                      .var ⟨"X86ISA", "R-X"⟩,
                      .var ⟨"X86ISA", "X86"⟩]),
                  .var ⟨"X86ISA", "BYTE0"⟩])))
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
              .var ⟨"X86ISA", "R-X"⟩,
              .var ⟨"X86ISA", "ADDR"⟩,
              .var ⟨"ACL2", "N"⟩]))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "RVM08$INLINE"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "ADDR"⟩,
                .var ⟨"X86ISA", "X86"⟩]),
            .var ⟨"X86ISA", "R-X"⟩,
            .var ⟨"X86ISA", "ADDR"⟩,
            .var ⟨"ACL2", "N"⟩]))
        (.call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .quote (.symbol ⟨"X86ISA", "RB-1"⟩),
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .quote (.integer (0)),
                .call ⟨"COMMON-LISP", "CONS"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "X86"⟩,
                    .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "RB-1"⟩),
      .var ⟨"X86ISA", "R-X"⟩,
      .var ⟨"X86ISA", "ADDR"⟩,
      .var ⟨"X86ISA", "X86"⟩,
      .var ⟨"ACL2", "N"⟩])

def rvmFormals : List Name := [⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩]
def rvm : Raw :=
  .ite
    (.call ⟨"X86ISA", "CANONICAL-ADDRESS-P$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"X86ISA", "ADDR"⟩]))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .call ⟨"X86ISA", "MEMI"⟩
              (RawArgs.ofList [
                .call ⟨"X86ISA", "N48$INLINE"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "ADDR"⟩]),
                .var ⟨"X86ISA", "X86"⟩]),
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "X86"⟩,
                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .quote (.symbol ⟨"X86ISA", "RVM08"⟩),
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .quote (.integer (0)),
            .call ⟨"COMMON-LISP", "CONS"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "X86"⟩,
                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))

def n48Formals : List Name := [⟨"ACL2", "X"⟩]
def n48 : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (48)),
      .var ⟨"ACL2", "X"⟩])

def observations : List (Object × Object × Object × Object × Object × Object × Object) := [
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (42))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (42), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (42))]]], Object.ofList [Object.nil, Object.integer (42), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (42))]]], Object.ofList [Object.nil, Object.integer (42), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (42))]]]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (255))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (255), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (255))]]], Object.ofList [Object.nil, Object.integer (255), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (255))]]], Object.ofList [Object.nil, Object.integer (255), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (255))]]]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ACCESS"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (0), Object.nil], Object.ofList [Object.nil, Object.integer (0), Object.nil], Object.ofList [Object.nil, Object.integer (0), Object.nil]),
  (Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (281474976710655))) (Object.integer (99))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (99), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (281474976710655))) (Object.integer (99))]]], Object.ofList [Object.nil, Object.integer (99), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (281474976710655))) (Object.integer (99))]]], Object.ofList [Object.nil, Object.integer (99), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (281474976710655))) (Object.integer (99))]]]),
  (Object.integer (-140737488355328), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355328))) (Object.integer (128))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (128), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355328))) (Object.integer (128))]]], Object.ofList [Object.nil, Object.integer (128), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355328))) (Object.integer (128))]]], Object.ofList [Object.nil, Object.integer (128), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355328))) (Object.integer (128))]]]),
  (Object.integer (140737488355327), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355327))) (Object.integer (3))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (3), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355327))) (Object.integer (3))]]], Object.ofList [Object.nil, Object.integer (3), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355327))) (Object.integer (3))]]], Object.ofList [Object.nil, Object.integer (3), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355327))) (Object.integer (3))]]]),
  (Object.integer (140737488355328), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355328))) (Object.integer (125))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RVM08"⟩).get (by decide)), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355328))) (Object.integer (125))]]], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RB-1"⟩).get (by decide)), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355328))) (Object.integer (125))]]], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RB-1"⟩).get (by decide)), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (140737488355328))) (Object.integer (125))]]]),
  (Object.integer (-140737488355329), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RVM08"⟩).get (by decide)), Object.integer (0), Object.nil], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RB-1"⟩).get (by decide)), Object.integer (0), Object.nil], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RB-1"⟩).get (by decide)), Object.integer (0), Object.nil]),
  (Object.rational (Rat.divInt (1) 2), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RVM08"⟩).get (by decide)), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RB-1"⟩).get (by decide)), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RB-1"⟩).get (by decide)), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ACCESS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RVM08"⟩).get (by decide)), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RB-1"⟩).get (by decide)), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "RB-1"⟩).get (by decide)), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (-1))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (-1))]]], Object.ofList [Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (-1))]]], Object.ofList [Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (-1))]]]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.rational (Rat.divInt (3) 2))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.rational (Rat.divInt (3) 2))]]], Object.ofList [Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.rational (Rat.divInt (3) 2))]]], Object.ofList [Object.nil, Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.rational (Rat.divInt (3) 2))]]]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (99))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "SYSTEM"⟩).get (by decide)), Object.ofList [Object.nil, Object.integer (99), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (99))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))], Object.ofList [Object.nil, Object.integer (99), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (99))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))], Object.ofList [Object.nil, Object.integer (99), Object.cons (Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (99))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))]),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (55))]], Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "SYSTEM"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.ofList [Object.nil, Object.integer (55), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (55))]]], Object.ofList [Object.nil, Object.integer (55), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (55))]]], Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "SYSTEM"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))),
  (Object.integer (7), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (55))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.nil, Object.ofList [Object.nil, Object.integer (55), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (55))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))], Object.ofList [Object.nil, Object.integer (55), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (55))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))], Object.nil)]

end Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead.Source
