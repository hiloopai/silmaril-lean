-- Generated from the pinned MS writer fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.MsWriter.Source

open Standard Translated

def writeName : Name := ⟨"X86ISA", "!MS"⟩
def writeFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86"⟩]
def write : Raw :=
  .call ⟨"X86ISA", "!MS$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def writeAName : Name := ⟨"X86ISA", "!MS$A"⟩
def writeAFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86$A"⟩]
def writeA : Raw :=
  .call ⟨"X86ISA", "XW"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "MS"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def fixFormals : List Name := [⟨"ACL2", "X"⟩]
def fixCase : Raw := .var ⟨"ACL2", "X"⟩

def observations : List (Object × Object × Object) := [
  (Object.nil, Object.nil, Object.nil),
  (Object.integer (0), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.integer (0))]]),
  (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "REASON"⟩).get (by decide))) (Object.integer (17)), Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "REASON"⟩).get (by decide))) (Object.integer (17)))]]),
  (Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.integer (7))]], Object.nil),
  (Object.nil, Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.integer (7))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))),
  (Object.string [110, 101, 119], Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.integer (7))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.string [110, 101, 119])]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)))),
  (Object.nil, Object.ofList [Object.ofList [Object.integer (9)]], Object.ofList [Object.ofList [Object.integer (9)]]),
  (Object.integer (43), Object.ofList [Object.ofList [Object.integer (9)]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.integer (43))], Object.ofList [Object.integer (9)]]),
  (Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.integer (0))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)))),
  (Object.truth, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (13))]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (13)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.truth)]]),
  (Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.integer (7)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (13))]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MS"⟩).get (by decide))]) (Object.integer (7)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (13))]])]

end Silmaril.Logic.ACL2.X86Run.Status.MsWriter.Source
