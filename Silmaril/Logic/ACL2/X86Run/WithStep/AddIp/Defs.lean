module

public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddIp

open Standard Object

def addName : Name := ⟨"X86ISA", "ADD-TO-*IP$INLINE"⟩

def segmentLimitKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-LIMIT"⟩).get (by decide))

def segmentLimit (index state : Object) : Object :=
  Status.persistentRead segmentLimitKey index state

def canonical (value : Object) : Object := ofBool (Status.Environment.signedByteP 48 value)

def nonCanonical : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-INSTRUCTION-POINTER"⟩).get (by decide))

def outOfSegment : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "OUT-OF-SEGMENT-INSTRUCTION-POINTER"⟩).get (by decide))

def unimplementedMode : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "UNIMPLEMENTED-PROC-MODE"⟩).get (by decide))

/-- The logical result is a two-element ACL2 list containing the flag and value. -/
def add (mode ip delta state : Object) : Object :=
  let sum := ip.binaryAdd delta
  let success := ofList [nil, sum]
  if mode.eql (integer 0) = nil then
    if mode.eql (integer 1) = nil then
      ofList [ofList [unimplementedMode, mode], integer 0]
    else
      let limit := ReadIp.n32 (segmentLimit (integer 1) state)
      let inRange := if (sum.less (integer 0)).logicalNot = nil then nil else (limit.less sum).logicalNot
      if inRange = nil then ofList [ofList [outOfSegment, limit, sum], integer 0] else success
  else
    if canonical sum = nil then ofList [ofList [nonCanonical, sum], integer 0] else success

end Silmaril.Logic.ACL2.X86Run.WithStep.AddIp
