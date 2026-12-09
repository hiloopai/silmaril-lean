module

public import Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm.Source
public import Silmaril.Logic.ACL2.X86Run.Status.EnvironmentDefs
public import Silmaril.Logic.ACL2.Standard.Pure.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm

open Standard Object Status.Environment

def headerKey : Object := .symbol ((Symbol.ofName? ⟨"KEYWORD", "HEADER"⟩).get (by decide))
def defaultKey : Object := .symbol ((Symbol.ofName? ⟨"KEYWORD", "DEFAULT"⟩).get (by decide))
def missingOpcode : Object := .symbol ((Symbol.ofName? ⟨"ACL2", "X"⟩).get (by decide))

/-- Return the suffix starting at the first matching keyword position.
ACL2's logical EQ is object equality even off guard. -/
def assocKeyword (key : Object) : Object → Object
  | .cons first rest =>
    if key = first then .cons first rest
    else match rest with
      | .cons _ tail => assocKeyword key tail
      | _ => nil
  | _ => nil

def header (_name array : Object) : Object := assocEqual headerKey array

def arrayDefault (name array : Object) : Object :=
  (assocKeyword defaultKey (header name array).cdr).cdr.car

/-- ACL2's logical array read uses the first matching alist entry. The
reserved header key and a NIL association both select the stored default. -/
def aref1 (name array index : Object) : Object :=
  let entry := if index = headerKey then nil else assocEqual index array
  if entry = nil then arrayDefault name array else entry.cdr

def array64 : Object := Source.table64.value?.get (by decide +kernel)
def array32 : Object := Source.table32.value?.get (by decide +kernel)

def name64 : Object :=
  .symbol ((Symbol.ofName? ⟨"X86ISA", "64-BIT-MODE-ONE-BYTE-HAS-MODR/M"⟩).get (by decide))

def name32 : Object :=
  .symbol ((Symbol.ofName? ⟨"X86ISA", "32-BIT-MODE-ONE-BYTE-HAS-MODR/M"⟩).get (by decide))

def mode64 (opcode : Object) : Object := aref1 name64 array64 opcode
def mode32 (opcode : Object) : Object := aref1 name32 array32 opcode

def queryName : Name := ⟨"X86ISA", "ONE-BYTE-OPCODE-MODR/M-P$INLINE"⟩

/-- The mode and the array key enter the translated query unchanged. -/
def query (mode opcode : Object) : Object :=
  if mode = integer 0 then mode64 opcode else mode32 opcode

def byteIndex (key : Object) : Bool :=
  key.integerValue?.any (fun i => decide (0 ≤ i ∧ i < 256))

end Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm
