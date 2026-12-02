module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode

open Standard Object

def modeName : Name := ⟨"X86ISA", "X86-OPERATION-MODE"⟩

def msrKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))

/-- Logical MSRI preserves the index object in its sparse record key. -/
def msr (index state : Object) : Object := Status.persistentRead msrKey index state

def n12 (value : Object) : Object := loghead (integer 12) value

def descriptorL (value : Object) : Object := fixedWidthProjection 16 1 9 value

def eferLma (value : Object) : Object := fixedWidthProjection 12 1 10 value

/-- The translated predicate checks IA32_EFER.LMA and CS.L. -/
def mode64 (state : Object) : Object :=
  let lma := eferLma (n12 (msr (integer 0) state))
  let csL := descriptorL (AddressSize.segmentAttribute (integer 1) state)
  if lma.equal (integer 1) = nil then nil else csL.equal (integer 1)

def mode (state : Object) : Object :=
  if mode64 state = nil then integer 1 else integer 0

end Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode
