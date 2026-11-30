-- Generated from corpus/acl2/x86-logical-schema/boolean-readers-8.7.json.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders.Source

open Standard Translated

def enablePeripheralsName : Name := ⟨"X86ISA", "ENABLE-PERIPHERALS"⟩
def enablePeripheralsFormals : List Name := [⟨"X86ISA", "X86"⟩]
def enablePeripherals : Raw :=
  .call ⟨"X86ISA", "ENABLE-PERIPHERALS$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def enablePeripheralsAName : Name := ⟨"X86ISA", "ENABLE-PERIPHERALS$A"⟩
def enablePeripheralsAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def enablePeripheralsA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def handleExceptionsName : Name := ⟨"X86ISA", "HANDLE-EXCEPTIONS"⟩
def handleExceptionsFormals : List Name := [⟨"X86ISA", "X86"⟩]
def handleExceptions : Raw :=
  .call ⟨"X86ISA", "HANDLE-EXCEPTIONS$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def handleExceptionsAName : Name := ⟨"X86ISA", "HANDLE-EXCEPTIONS$A"⟩
def handleExceptionsAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def handleExceptionsA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def fixFormals : List Name := [⟨"ACL2", "X"⟩]
def fixCase : Raw :=
  .call ⟨"ACL2", "BOOL-FIX$INLINE"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])

def observations : List (Object × Object × Object) := [
  (Object.nil, Object.truth, Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]]]], Object.nil, Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]]]], Object.truth, Object.nil),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]]]], Object.nil, Object.nil),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]) (Object.integer (7)), Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]]]], Object.truth, Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]]]], Object.truth, Object.truth),
  (Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.nil, Object.nil),
  (Object.integer (0), Object.truth, Object.truth),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))]]]], Object.truth, Object.nil),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))]]]], Object.nil, Object.truth)]

end Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders.Source
