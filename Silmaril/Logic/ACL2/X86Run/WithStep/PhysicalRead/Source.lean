-- Generated from the certified ACL2 8.7 logical physical read bodies.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead.Source

open Standard Translated

def read32Formals : List Name := [⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩]
def read32 : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "NOT"⟩
      (RawArgs.ofList [
        .call ⟨"X86ISA", "APP-VIEW"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "X86"⟩])]))
    (.lambda [⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩]
      (.lambda [⟨"X86ISA", "BYTE0"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "ADDR"⟩]
        (.lambda [⟨"X86ISA", "BYTE1"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BYTE0"⟩]
          (.lambda [⟨"X86ISA", "WORD0"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "ADDR"⟩]
            (.lambda [⟨"X86ISA", "BYTE2"⟩, ⟨"X86ISA", "WORD0"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "ADDR"⟩]
              (.lambda [⟨"X86ISA", "BYTE3"⟩, ⟨"X86ISA", "WORD0"⟩, ⟨"X86ISA", "BYTE2"⟩]
                (.lambda [⟨"X86ISA", "WORD1"⟩, ⟨"X86ISA", "WORD0"⟩]
                  (.call ⟨"ACL2", "BINARY-LOGIOR"⟩
                    (RawArgs.ofList [
                      .call ⟨"COMMON-LISP", "ASH"⟩
                        (RawArgs.ofList [
                          .var ⟨"X86ISA", "WORD1"⟩,
                          .quote (.integer (16))]),
                      .var ⟨"X86ISA", "WORD0"⟩]))
                  (RawArgs.ofList [
                    .call ⟨"ACL2", "BINARY-LOGIOR"⟩
                      (RawArgs.ofList [
                        .call ⟨"COMMON-LISP", "ASH"⟩
                          (RawArgs.ofList [
                            .var ⟨"X86ISA", "BYTE3"⟩,
                            .quote (.integer (8))]),
                        .var ⟨"X86ISA", "BYTE2"⟩]),
                    .var ⟨"X86ISA", "WORD0"⟩]))
                (RawArgs.ofList [
                  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
                    (RawArgs.ofList [
                      .quote (.integer (8)),
                      .call ⟨"X86ISA", "MEMI"⟩
                        (RawArgs.ofList [
                          .call ⟨"ACL2", "BINARY-+"⟩
                            (RawArgs.ofList [
                              .quote (.integer (3)),
                              .var ⟨"X86ISA", "ADDR"⟩]),
                          .var ⟨"X86ISA", "X86"⟩])]),
                  .var ⟨"X86ISA", "WORD0"⟩,
                  .var ⟨"X86ISA", "BYTE2"⟩]))
              (RawArgs.ofList [
                .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
                  (RawArgs.ofList [
                    .quote (.integer (8)),
                    .call ⟨"X86ISA", "MEMI"⟩
                      (RawArgs.ofList [
                        .call ⟨"ACL2", "BINARY-+"⟩
                          (RawArgs.ofList [
                            .quote (.integer (2)),
                            .var ⟨"X86ISA", "ADDR"⟩]),
                        .var ⟨"X86ISA", "X86"⟩])]),
                .var ⟨"X86ISA", "WORD0"⟩,
                .var ⟨"X86ISA", "X86"⟩,
                .var ⟨"X86ISA", "ADDR"⟩]))
            (RawArgs.ofList [
              .call ⟨"ACL2", "BINARY-LOGIOR"⟩
                (RawArgs.ofList [
                  .call ⟨"COMMON-LISP", "ASH"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "BYTE1"⟩,
                      .quote (.integer (8))]),
                  .var ⟨"X86ISA", "BYTE0"⟩]),
              .var ⟨"X86ISA", "X86"⟩,
              .var ⟨"X86ISA", "ADDR"⟩]))
          (RawArgs.ofList [
            .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
              (RawArgs.ofList [
                .quote (.integer (8)),
                .call ⟨"X86ISA", "MEMI"⟩
                  (RawArgs.ofList [
                    .call ⟨"ACL2", "BINARY-+"⟩
                      (RawArgs.ofList [
                        .quote (.integer (1)),
                        .var ⟨"X86ISA", "ADDR"⟩]),
                    .var ⟨"X86ISA", "X86"⟩])]),
            .var ⟨"X86ISA", "ADDR"⟩,
            .var ⟨"X86ISA", "X86"⟩,
            .var ⟨"X86ISA", "BYTE0"⟩]))
        (RawArgs.ofList [
          .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
            (RawArgs.ofList [
              .quote (.integer (8)),
              .call ⟨"X86ISA", "MEMI"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "ADDR"⟩,
                  .var ⟨"X86ISA", "X86"⟩])]),
          .var ⟨"X86ISA", "X86"⟩,
          .var ⟨"X86ISA", "ADDR"⟩]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "IFIX"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "ADDR"⟩]),
        .var ⟨"X86ISA", "X86"⟩]))
    (.quote (.integer (0)))

def read64Formals : List Name := [⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩]
def read64 : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩]
    (.ite
      (.call ⟨"COMMON-LISP", "NOT"⟩
        (RawArgs.ofList [
          .call ⟨"X86ISA", "APP-VIEW"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "X86"⟩])]))
      (.lambda [⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩]
        (.lambda [⟨"X86ISA", "DWORD0"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "ADDR"⟩]
          (.lambda [⟨"X86ISA", "DWORD1"⟩, ⟨"X86ISA", "DWORD0"⟩]
            (.call ⟨"ACL2", "BINARY-LOGIOR"⟩
              (RawArgs.ofList [
                .call ⟨"COMMON-LISP", "ASH"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "DWORD1"⟩,
                    .quote (.integer (32))]),
                .var ⟨"X86ISA", "DWORD0"⟩]))
            (RawArgs.ofList [
              .call ⟨"X86ISA", "RM-LOW-32$INLINE"⟩
                (RawArgs.ofList [
                  .call ⟨"ACL2", "BINARY-+"⟩
                    (RawArgs.ofList [
                      .quote (.integer (4)),
                      .var ⟨"X86ISA", "ADDR"⟩]),
                  .var ⟨"X86ISA", "X86"⟩]),
              .var ⟨"X86ISA", "DWORD0"⟩]))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "RM-LOW-32$INLINE"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "ADDR"⟩,
                .var ⟨"X86ISA", "X86"⟩]),
            .var ⟨"X86ISA", "X86"⟩,
            .var ⟨"X86ISA", "ADDR"⟩]))
        (RawArgs.ofList [
          .call ⟨"ACL2", "IFIX"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "ADDR"⟩]),
          .var ⟨"X86ISA", "X86"⟩]))
      (.quote (.integer (0))))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "RM-LOW-64"⟩),
      .var ⟨"X86ISA", "ADDR"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def observations : List (Object × Object × Object × Object) := [
  (Object.integer (16), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (16))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (17))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (18))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (19))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (20))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (21))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (22))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (23))) (Object.integer (239))]], Object.integer (1732584193), Object.integer (17279655951921914625)),
  (Object.integer (15), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (16))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (17))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (18))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (19))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (20))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (21))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (22))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (23))) (Object.integer (239))]], Object.integer (1159921920), Object.integer (14820090075427307776)),
  (Object.integer (17), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (16))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (17))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (18))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (19))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (20))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (21))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (22))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (23))) (Object.integer (239))]], Object.integer (2305246499), Object.integer (67498656062194979)),
  (Object.integer (16), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.truth), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (16))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (17))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (18))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (19))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (20))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (21))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (22))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (23))) (Object.integer (239))]], Object.integer (0), Object.integer (0)),
  (Object.integer (16), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.integer (0)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (16))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (17))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (18))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (19))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (20))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (21))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (22))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (23))) (Object.integer (239))]], Object.integer (0), Object.integer (0)),
  (Object.integer (16), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (16))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (17))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (18))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (19))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (20))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (21))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (22))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (23))) (Object.integer (239))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (1732584193), Object.integer (17279655951921914625)),
  (Object.integer (0), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (1))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (2))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (3))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (5))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (6))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (239))]], Object.integer (1732584193), Object.integer (17279655951921914625)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (1))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (2))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (3))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (5))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (6))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (239))]], Object.integer (1732584193), Object.integer (17279655951921914625)),
  (Object.rational (Rat.divInt (3) 2), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (1))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (2))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (3))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (5))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (6))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (239))]], Object.integer (1732584193), Object.integer (17279655951921914625)),
  (Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "ADDRESS"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (1))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (2))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (3))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (5))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (6))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (239))]], Object.integer (1732584193), Object.integer (17279655951921914625)),
  (Object.integer (-1), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (0))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (1))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (2))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (3))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (5))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (6))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (7))) (Object.integer (239))]], Object.integer (1159921920), Object.integer (14820090075427307776)),
  (Object.integer (16), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (16))) (Object.integer (-1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (17))) (Object.integer (256)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (18))) (Object.integer (259)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (19))) (Object.rational (Rat.divInt (3) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (20))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BYTE"⟩).get (by decide))), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (21))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (22))) (Object.integer (0)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (23))) (Object.integer (257))]], Object.integer (0), Object.integer (0)),
  (Object.integer (4503599627370492), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4503599627370492))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4503599627370493))) (Object.integer (35)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4503599627370494))) (Object.integer (69)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4503599627370495))) (Object.integer (103)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4503599627370496))) (Object.integer (137)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4503599627370497))) (Object.integer (171)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4503599627370498))) (Object.integer (205)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4503599627370499))) (Object.integer (239))]], Object.integer (1732584193), Object.integer (17279655951921914625)),
  (Object.integer (0), Object.nil, Object.integer (0), Object.integer (0)),
  (Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide)), Object.integer (0), Object.integer (0)),
  (Object.integer (0), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "STATE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (0), Object.integer (0))]

end Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead.Source
