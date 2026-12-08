module

public import Silmaril.Machine.BNIL.VeIRPlan

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

open VeIRCore

/-- The count precedes the trace triples in the arena. -/
def hasRoom (count capacity : Nat) : Bit :=
  .cmp .ult (cell count) (num capacity)

def traceField (count field : Nat) : Word :=
  .bin .add (num (count + 1 + field)) (.bin .mul (cell count) (num 3))

/-- The call site fixes the invocation index, operation and byte width.
    The address and payload are computed at run time. All four writes read
    the incoming count, including when the caller also writes other slots. -/
def record (count i : Nat) (op : MemOp) (width : Nat) (addr value : Word) : List Write :=
  let header := (i.toUInt64 <<< 9) ||| ((op.code <<< 8) ||| width.toUInt64)
  [(traceField count 0, .lit w64 header), (traceField count 1, addr),
   (traceField count 2, value), (num count, .bin .add (cell count) (num 1))]

end Silmaril.Machine.BNIL.VeIR.Plan
