module

public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs

open Standard Object Status

def ctrField : Object := .symbol ((Symbol.ofName? ⟨"KEYWORD", "CTR"⟩).get (by decide))
def supervisorField : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "IMPLICIT-SUPERVISOR-ACCESS"⟩).get (by decide))

def ctr (index state : Object) : Object := persistentRead ctrField index state
def supervisor (state : Object) : Object := persistentRead supervisorField nil state

def n22 (value : Object) : Object := loghead (integer 22) value
def wpBit (value : Object) : Object := fixedWidthProjection 32 1 16 value
def smepBit (value : Object) : Object := fixedWidthProjection 26 1 20 value
def smapBit (value : Object) : Object := fixedWidthProjection 26 1 21 value
def rpl (value : Object) : Object := fixedWidthProjection 16 2 0 value

def supervisorBit (value : Object) : Object := if value = nil then integer 0 else integer 1

def selectedCpl (supervisorValue state : Object) : Object :=
  if supervisorValue = nil then rpl (AddressModeDispatch.visible (integer 1) state) else integer 0

/-- Return the matching suffix of the cons spine, with NIL for an atomic tail. -/
def memberEqual (key : Object) : Object → Object
  | .cons value tail =>
    if key.equal value = nil then memberEqual key tail else .cons value tail
  | _ => nil

def accessFix (value : Object) : Object :=
  let read := Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide))
  let write := Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide))
  let execute := Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))
  if memberEqual value (ofList [read, write, execute]) = nil then read else value

def inputs (access state : Object) : Fin 6 → Object :=
  let cr0 := ReadIp.n32 (ctr (integer 0) state)
  let cr4 := n22 (ctr (integer 4) state)
  let supervisorValue := supervisor state
  ![wpBit cr0, smepBit cr4, smapBit cr4, supervisorBit supervisorValue,
    accessFix access, selectedCpl supervisorValue state]

/-- Derive all key locals while taking the result of the miss continuation explicitly. -/
def selectResult (linear access state miss : Object) : Object :=
  TranslationKeyInputs.selectResult linear (inputs access state) state miss

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs
