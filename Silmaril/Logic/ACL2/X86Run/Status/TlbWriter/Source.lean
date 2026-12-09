-- Generated from the pinned persistent TLB writer fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbWriter.Source

open Standard Translated

def writeFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86"⟩]
def write : Raw :=
  .call ⟨"X86ISA", "!TLB$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def writeAFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86$A"⟩]
def writeA : Raw :=
  .call ⟨"X86ISA", "XW"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "TLB"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def fixFormals : List Name := [⟨"ACL2", "X"⟩]
def fix : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"ACL2", "X"⟩]
    (.ite
      (.call ⟨"X86ISA", "TLBP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]))
      (.var ⟨"ACL2", "X"⟩)
      (.quote (.symbol ⟨"KEYWORD", "TLB"⟩)))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "TLB-FIX"⟩),
      .var ⟨"ACL2", "X"⟩])

def fixCaseFormals : List Name := [⟨"ACL2", "X"⟩]
def fixCase : Raw :=
  .call ⟨"X86ISA", "TLB-FIX"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])

def observations : List (Object × Object × Object × Object) := [
  (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))), Object.nil, Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]]),
  (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)))),
  (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))), Object.ofList [Object.ofList [Object.integer (9)]], Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))], Object.ofList [Object.integer (9)]]),
  (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (13))]], Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (13)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]]),
  (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))), Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide)))),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))),
  (Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))),
  (Object.ofList [Object.cons (Object.integer (0)) (Object.integer (1))], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil),
  (Object.cons (Object.integer (17)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil),
  (Object.cons (Object.cons (Object.integer (192)) (Object.integer (0))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil),
  (Object.cons (Object.cons (Object.integer (0)) (Object.integer (-1))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil),
  (Object.cons (Object.cons (Object.integer (128)) (Object.integer (1099511627775))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide))), Object.cons (Object.cons (Object.integer (128)) (Object.integer (1099511627775))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (1099511627775))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD-TAIL"⟩).get (by decide)))),
  (Object.cons (Object.cons (Object.integer (128)) (Object.integer (1099511627776))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (0)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (128)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)), Object.nil)]

end Silmaril.Logic.ACL2.X86Run.Status.TlbWriter.Source
