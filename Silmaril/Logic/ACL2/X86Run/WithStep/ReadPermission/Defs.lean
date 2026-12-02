module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission

open Standard Object

def readTag : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide))

def executeOnlyTag : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "EXECUTE-ONLY-CODE-SEGMENT"⟩).get (by decide))

def descriptorR (attributes : Object) : Object := fixedWidthProjection 16 1 1 attributes

/-- The translated permission test for the early error in RME08.
The nonzero-mode test uses ACL2 /= on all objects. -/
def denied (mode segment access state : Object) : Object :=
  if (mode.equal (integer 0)).logicalNot = nil then nil
  else if segment.equal (integer 1) = nil then nil
  else if access.equal readTag = nil then nil
  else
    let attributes := loghead (integer 16) (AddressSize.segmentAttribute segment state)
    (descriptorR attributes).equal (integer 0)

/-- Select the source's early error triple or the supplied address-and-read result. -/
def guarded (mode address segment access state continuation : Object) : Object :=
  if denied mode segment access state = nil then continuation
  else ofList [ofList [executeOnlyTag, address], integer 0, state]

end Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission
