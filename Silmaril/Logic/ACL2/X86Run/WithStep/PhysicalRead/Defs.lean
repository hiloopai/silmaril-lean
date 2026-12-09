module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Defs
public import Silmaril.Logic.ACL2.Standard.IntegerBits.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead

open Standard Object Status

/-- Place the high chunk above the low chunk using the source's ACL2 operations. -/
def join (width : Int) (low high : Object) : Object :=
  (high.ash (integer width)).binaryLogior low

def byte (address state : Object) : Object :=
  loghead (integer 8) (PeripheralClock.readByte address state)

def read32 (address state : Object) : Object :=
  if (appView state).logicalNot = nil then integer 0
  else
    let address := address.ifix
    let low := join 8 (byte address state) (byte ((integer 1).binaryAdd address) state)
    let high := join 8 (byte ((integer 2).binaryAdd address) state)
      (byte ((integer 3).binaryAdd address) state)
    join 16 low high

/-- Read the low doubleword first and reuse the same input state for the high one. -/
def read64 (address state : Object) : Object :=
  if (appView state).logicalNot = nil then integer 0
  else
    let address := address.ifix
    join 32 (read32 address state) (read32 ((integer 4).binaryAdd address) state)

end Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead
