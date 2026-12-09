module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Check
public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Peripherals

open Standard Object

def name : Name := ⟨"X86ISA", "X86-EXEC-PERIPHERALS"⟩

/-- Read the output byte from the incoming state, clear the marker, then
prepend to the logical TTY output buffer using the returned state. -/
def output (state : Object) : Object :=
  if PeripheralClock.readByte (integer 1017) state = integer 0 then state
  else
    let byte := PeripheralClock.readByte (integer 1016) state
    PeripheralTTY.write byte (PeripheralWrite.byte (integer 1017) (integer 0) state)

/-- On an empty input slot, take both projections from the same read result.
The NIL-byte branch still returns the second projection. -/
def input (state : Object) : Object :=
  if PeripheralClock.readByte (integer 1019) state = integer 0 then
    let result := PeripheralTTY.read state
    let byte := result.car
    let next := result.cdr.car
    if byte = nil then next
    else PeripheralWrite.byte (integer 1019) (integer 1)
      (PeripheralWrite.byte (integer 1018) byte next)
  else state

/-- Both previously supplied operations now have checked definitions. -/
def buffers : PeripheralClock.TTY := ⟨PeripheralTTY.read, PeripheralTTY.write⟩

/-- Interpret the complete pinned translated body over standard ACL2 objects. -/
def execute (state : Object) : Object := PeripheralClock.evalPeripherals buffers state

end Silmaril.Logic.ACL2.X86Run.Status.Peripherals
