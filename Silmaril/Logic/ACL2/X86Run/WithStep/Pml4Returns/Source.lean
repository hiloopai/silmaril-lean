-- Generated from the certified ACL2 8.7 logical PML4 return slices.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Source

open Standard Translated

def faultFormals : List Name := [⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩, ⟨"ACL2", "MV"⟩]
def fault : Raw :=
  .lambda [⟨"X86ISA", "VAL"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]
    (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "VAL"⟩]
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .quote (.symbol ⟨"X86ISA", "PAGE-FAULT"⟩),
          .call ⟨"COMMON-LISP", "CONS"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "VAL"⟩,
              .call ⟨"COMMON-LISP", "CONS"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "X86"⟩,
                  .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
      (RawArgs.ofList [
        .ite
          (.ite
            (.var ⟨"X86ISA", "MARKING-VIEW?"⟩)
            (.call ⟨"COMMON-LISP", "EQUAL"⟩
              (RawArgs.ofList [
                .call ⟨"X86ISA", "PAGE-PRESENT"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "ENTRY"⟩]),
                .quote (.integer (1))]))
            (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
          (.lambda [⟨"X86ISA", "ACCESSED"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩]
            (.ite
              (.call ⟨"COMMON-LISP", "EQUAL"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "ACCESSED"⟩,
                  .quote (.integer (0))]))
              (.call ⟨"X86ISA", "WM-LOW-64"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                  .call ⟨"X86ISA", "SET-ACCESSED-BIT"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "ENTRY"⟩]),
                  .var ⟨"X86ISA", "X86"⟩]))
              (.var ⟨"X86ISA", "X86"⟩))
            (RawArgs.ofList [
              .call ⟨"X86ISA", "ACCESSED-BIT"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "ENTRY"⟩]),
              .var ⟨"X86ISA", "X86"⟩,
              .var ⟨"X86ISA", "ENTRY"⟩,
              .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩]))
          (.var ⟨"X86ISA", "X86"⟩),
        .var ⟨"X86ISA", "VAL"⟩]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "MV-NTH"⟩
        (RawArgs.ofList [
          .quote (.integer (1)),
          .var ⟨"ACL2", "MV"⟩]),
      .call ⟨"ACL2", "MV-NTH"⟩
        (RawArgs.ofList [
          .quote (.integer (2)),
          .var ⟨"ACL2", "MV"⟩]),
      .var ⟨"X86ISA", "ENTRY"⟩,
      .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
      .var ⟨"X86ISA", "MARKING-VIEW?"⟩])

def finishFormals : List Name := [⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩, ⟨"ACL2", "MV"⟩]
def finish : Raw :=
  .lambda [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]
    (.lambda [⟨"X86ISA", "FLAG"⟩, ⟨"ACL2", "(THE (UNSIGNED-BYTE 52) P-ADDR)"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]
      (.lambda [⟨"X86ISA", "P-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩, ⟨"X86ISA", "FLAG"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩]
        (.lambda [⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "FLAG"⟩, ⟨"X86ISA", "P-ADDR"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]
          (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ADDR"⟩, ⟨"X86ISA", "FLAG"⟩]
            (.ite
              (.var ⟨"X86ISA", "FLAG"⟩)
              (.call ⟨"COMMON-LISP", "CONS"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "FLAG"⟩,
                  .call ⟨"COMMON-LISP", "CONS"⟩
                    (RawArgs.ofList [
                      .quote (.integer (0)),
                      .call ⟨"COMMON-LISP", "CONS"⟩
                        (RawArgs.ofList [
                          .var ⟨"X86ISA", "X86"⟩,
                          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
              (.call ⟨"COMMON-LISP", "CONS"⟩
                (RawArgs.ofList [
                  .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
                  .call ⟨"COMMON-LISP", "CONS"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "P-ADDR"⟩,
                      .call ⟨"COMMON-LISP", "CONS"⟩
                        (RawArgs.ofList [
                          .var ⟨"X86ISA", "X86"⟩,
                          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])])))
            (RawArgs.ofList [
              .ite
                (.var ⟨"X86ISA", "MARKING-VIEW?"⟩)
                (.lambda [⟨"X86ISA", "ACCESSED"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩]
                  (.ite
                    (.call ⟨"COMMON-LISP", "EQUAL"⟩
                      (RawArgs.ofList [
                        .var ⟨"X86ISA", "ACCESSED"⟩,
                        .quote (.integer (0))]))
                    (.call ⟨"X86ISA", "WM-LOW-64"⟩
                      (RawArgs.ofList [
                        .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                        .call ⟨"X86ISA", "SET-ACCESSED-BIT"⟩
                          (RawArgs.ofList [
                            .var ⟨"X86ISA", "ENTRY"⟩]),
                        .var ⟨"X86ISA", "X86"⟩]))
                    (.var ⟨"X86ISA", "X86"⟩))
                  (RawArgs.ofList [
                    .call ⟨"X86ISA", "ACCESSED-BIT"⟩
                      (RawArgs.ofList [
                        .var ⟨"X86ISA", "ENTRY"⟩]),
                    .var ⟨"X86ISA", "X86"⟩,
                    .var ⟨"X86ISA", "ENTRY"⟩,
                    .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩]))
                (.var ⟨"X86ISA", "X86"⟩),
              .var ⟨"X86ISA", "P-ADDR"⟩,
              .var ⟨"X86ISA", "FLAG"⟩]))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "RM-LOW-64"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                .var ⟨"X86ISA", "X86"⟩]),
            .var ⟨"X86ISA", "FLAG"⟩,
            .var ⟨"X86ISA", "P-ADDR"⟩,
            .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
            .var ⟨"X86ISA", "X86"⟩,
            .var ⟨"X86ISA", "MARKING-VIEW?"⟩]))
        (RawArgs.ofList [
          .var ⟨"ACL2", "(THE (UNSIGNED-BYTE 52) P-ADDR)"⟩,
          .var ⟨"X86ISA", "MARKING-VIEW?"⟩,
          .var ⟨"X86ISA", "FLAG"⟩,
          .var ⟨"X86ISA", "X86"⟩,
          .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩]))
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
        .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
        .var ⟨"X86ISA", "MARKING-VIEW?"⟩]))
    (RawArgs.ofList [
      .var ⟨"ACL2", "MV"⟩,
      .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
      .var ⟨"X86ISA", "MARKING-VIEW?"⟩])

def faultObservations : List (Object × Object × Object × Object × Object) := [
  (Object.cons (Object.integer (1)) (Object.integer (0)), Object.integer (16), Object.truth, Object.ofList [Object.symbol ((Symbol.ofName? ⟨"ACL2", "FLAG"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "PAGE-FAULT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.ofList [Object.integer (16), Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKED"⟩).get (by decide))) (Object.cons (Object.integer (1)) (Object.integer (0))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]]),
  (Object.cons (Object.integer (1)) (Object.integer (0)), Object.integer (16), Object.nil, Object.ofList [Object.symbol ((Symbol.ofName? ⟨"ACL2", "FLAG"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "PAGE-FAULT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.cons (Object.integer (0)) (Object.integer (0)), Object.integer (16), Object.truth, Object.ofList [Object.symbol ((Symbol.ofName? ⟨"ACL2", "FLAG"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "PAGE-FAULT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.cons (Object.integer (1)) (Object.integer (1)), Object.integer (16), Object.truth, Object.ofList [Object.symbol ((Symbol.ofName? ⟨"ACL2", "FLAG"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "PAGE-FAULT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]),
  (Object.cons (Object.integer (1)) (Object.integer (0)), Object.integer (16), Object.integer (0), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"ACL2", "FLAG"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "PAGE-FAULT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.ofList [Object.integer (16), Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKED"⟩).get (by decide))) (Object.cons (Object.integer (1)) (Object.integer (0))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))]]),
  (Object.cons (Object.integer (1)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.truth, Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "FLAG"⟩).get (by decide))) (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "PAGE-FAULT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.nil]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENTRY"⟩).get (by decide)), Object.integer (16), Object.truth, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RESULT"⟩).get (by decide)), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "PAGE-FAULT"⟩).get (by decide)), Object.nil, Object.nil]),
  (Object.cons (Object.integer (1)) (Object.integer (0)), Object.integer (16), Object.truth, Object.ofList [Object.symbol ((Symbol.ofName? ⟨"ACL2", "FLAG"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"X86ISA", "PAGE-FAULT"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.ofList [Object.integer (16), Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKED"⟩).get (by decide))) (Object.cons (Object.integer (1)) (Object.integer (0))), Object.nil]])]

def finishObservations : List (Object × Object × Object × Object) := [
  (Object.integer (16), Object.truth, Object.ofList [Object.nil, Object.integer (32), Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))], Object.ofList [Object.nil, Object.integer (32), Object.ofList [Object.integer (16), Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKED"⟩).get (by decide))) (Object.cons (Object.integer (1)) (Object.integer (0))), Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))]]),
  (Object.integer (16), Object.nil, Object.ofList [Object.nil, Object.integer (32), Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))], Object.ofList [Object.nil, Object.integer (32), Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))]),
  (Object.integer (16), Object.truth, Object.ofList [Object.symbol ((Symbol.ofName? ⟨"COMMON-LISP", "ERROR"⟩).get (by decide)), Object.integer (32), Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"COMMON-LISP", "ERROR"⟩).get (by decide)), Object.integer (0), Object.ofList [Object.integer (16), Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKED"⟩).get (by decide))) (Object.cons (Object.integer (0)) (Object.integer (0))), Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))]]),
  (Object.integer (16), Object.truth, Object.ofList [Object.integer (0), Object.integer (32), Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))], Object.ofList [Object.integer (0), Object.integer (0), Object.ofList [Object.integer (16), Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKED"⟩).get (by decide))) (Object.cons (Object.integer (1)) (Object.integer (0))), Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))]]),
  (Object.integer (16), Object.truth, Object.ofList [Object.nil, Object.integer (32), Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))], Object.ofList [Object.nil, Object.integer (32), Object.cons (Object.cons (Object.integer (1)) (Object.integer (1))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))]),
  (Object.integer (16), Object.integer (0), Object.ofList [Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OFF-GUARD"⟩).get (by decide)), Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))], Object.ofList [Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OFF-GUARD"⟩).get (by decide)), Object.ofList [Object.integer (16), Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKED"⟩).get (by decide))) (Object.cons (Object.integer (1)) (Object.integer (0))), Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "CHANGED"⟩).get (by decide)))]]),
  (Object.integer (16), Object.truth, Object.cons (Object.nil) (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OFF-GUARD"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))), Object.ofList [Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "OFF-GUARD"⟩).get (by decide)), Object.nil]),
  (Object.integer (16), Object.truth, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RESULT"⟩).get (by decide)), Object.ofList [Object.nil, Object.nil, Object.nil]),
  (Object.integer (16), Object.truth, Object.ofList [Object.nil, Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))], Object.ofList [Object.nil, Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "STATE"⟩).get (by decide))])]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Source
