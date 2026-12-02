-- Generated from the pinned cache lookup fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Source

open Standard Translated

def honsEqualFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def honsEqual : Raw :=
  .call ⟨"COMMON-LISP", "EQUAL"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩,
      .var ⟨"ACL2", "Y"⟩])

def honsAssocEqualFormals : List Name := [⟨"ACL2", "KEY"⟩, ⟨"ACL2", "ALIST"⟩]
def honsAssocEqual : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "ATOM"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "ALIST"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
    (.ite
      (.ite
        (.call ⟨"COMMON-LISP", "CONSP"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CAR"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "ALIST"⟩])]))
        (.call ⟨"ACL2", "HONS-EQUAL"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "KEY"⟩,
            .call ⟨"COMMON-LISP", "CAR"⟩
              (RawArgs.ofList [
                .call ⟨"COMMON-LISP", "CAR"⟩
                  (RawArgs.ofList [
                    .var ⟨"ACL2", "ALIST"⟩])])]))
        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
      (.call ⟨"COMMON-LISP", "CAR"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "ALIST"⟩]))
      (.call ⟨"ACL2", "HONS-ASSOC-EQUAL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "KEY"⟩,
          .call ⟨"COMMON-LISP", "CDR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "ALIST"⟩])])))

def honsGetFormals : List Name := [⟨"ACL2", "KEY"⟩, ⟨"ACL2", "ALIST"⟩]
def honsGet : Raw :=
  .call ⟨"ACL2", "HONS-ASSOC-EQUAL"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "KEY"⟩,
      .var ⟨"ACL2", "ALIST"⟩])

def tlbFormals : List Name := [⟨"X86ISA", "X86"⟩]
def tlb : Raw :=
  .call ⟨"X86ISA", "TLB$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def tlbAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def tlbA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "TLB"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def lookupFormals : List Name := [⟨"X86ISA", "TLB-KEY"⟩, ⟨"X86ISA", "TLB"⟩]
def lookup : Raw :=
  .call ⟨"COMMON-LISP", "CDR"⟩
    (RawArgs.ofList [
      .call ⟨"ACL2", "HONS-GET"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "TLB-KEY"⟩,
          .var ⟨"X86ISA", "TLB"⟩])])

def selectFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "TLB-KEY"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩]
def select : Raw :=
  .lambda [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "TLB-ENTRY"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩]
    (.ite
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
      (.var ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩))
    (RawArgs.ofList [
      .var ⟨"X86ISA", "LIN-ADDR"⟩,
      .call ⟨"COMMON-LISP", "CDR"⟩
        (RawArgs.ofList [
          .call ⟨"ACL2", "HONS-GET"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "TLB-KEY"⟩,
              .call ⟨"X86ISA", "TLB"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "X86"⟩])])]),
      .var ⟨"X86ISA", "X86"⟩,
      .var ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩])

def lookupObservations : List (Object × Object × Object) := [
  (Object.integer (64), Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))), Object.cons (Object.integer (64)) (Object.integer (7))),
  (Object.integer (0), Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))), Object.cons (Object.integer (0)) (Object.integer (0))),
  (Object.integer (1), Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))), Object.nil),
  (Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil),
  (Object.integer (0), Object.integer (17), Object.nil),
  (Object.nil, Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))) (Object.cons (Object.cons (Object.nil) (Object.integer (5))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))), Object.cons (Object.nil) (Object.integer (5))),
  (Object.nil, Object.cons (Object.nil) (Object.cons (Object.cons (Object.nil) (Object.integer (5))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))), Object.cons (Object.nil) (Object.integer (5))),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "KEY"⟩).get (by decide)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "KEY"⟩).get (by decide))]) (Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "KEY"⟩).get (by decide))) (Object.integer (11))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "KEY"⟩).get (by decide))]),
  (Object.cons (Object.integer (1)) (Object.integer (2)), Object.cons (Object.cons (Object.cons (Object.integer (1)) (Object.integer (2))) (Object.integer (6))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.cons (Object.integer (1)) (Object.integer (2))) (Object.integer (6))),
  (Object.rational (Rat.divInt (1) 2), Object.cons (Object.cons (Object.rational (Rat.divInt (1) 2)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.rational (Rat.divInt (1) 2)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide))))]

def stateObservations : List (Object × Object × Object × Object × Object × Object × Object) := [
  (Object.integer (17), Object.integer (64), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))), Object.integer (7), Object.ofList [Object.nil, Object.integer (28689), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))]]]),
  (Object.integer (17), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))), Object.integer (0), Object.ofList [Object.nil, Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))]]]),
  (Object.integer (17), Object.integer (128), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide))),
  (Object.integer (17), Object.integer (0), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide))),
  (Object.integer (17), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide))),
  (Object.integer (17), Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (-1))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide))),
  (Object.integer (17), Object.integer (0), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))), Object.integer (0), Object.ofList [Object.nil, Object.integer (17), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)))]),
  (Object.rational (Rat.divInt (3) 2), Object.integer (64), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))]], Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "MISS"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))), Object.integer (7), Object.ofList [Object.nil, Object.integer (28672), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (7))) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (64)) (Object.integer (9))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))))]]])]

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Source
