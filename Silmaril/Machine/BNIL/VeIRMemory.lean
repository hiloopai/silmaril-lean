module

public import Silmaril.Machine.BNIL.VeIRPlan

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

open VeIRCore

/-- The access width is static. On a nonwrapping region a base subtraction
    that underflows is larger than the last legal start of a nonempty access. -/
def regionFits (r : MemRegion) (width : Nat) (addr : Word) : Bit :=
  if width ≤ r.size then
    .cmp .ule (.bin .sub addr (.lit w64 r.base)) (num (r.size - width))
  else .lit w1 0

def anyRegion (width : Nat) (addr : Word) : List MemRegion → Bit
  | [] => .lit w1 0
  | r :: rs =>
    if rs.isEmpty then regionFits r width addr
    else .bin .or (regionFits r width addr) (anyRegion width addr rs)

def inBounds (layout : MemoryLayout) (width : Nat) (addr : Word) : Bit :=
  anyRegion width addr layout.regions

/-- The bounds branch precedes every byte operation. Thus the final region
    needs no test here. Fold its start and the arena offset into one literal. -/
def byteBias (width : Nat) (addr : Word) (offset : Nat) : List MemRegion → Word
  | [] => num 0
  | r :: rs =>
    let bias := Scalar.lit w64 (offset.toUInt64 - r.base)
    if rs.isEmpty then bias
    else .mux (regionFits r width addr) bias (byteBias width addr (offset + r.size) rs)

def byteAddr (layout : MemoryLayout) (byteBase width : Nat) (addr : Word) (i : Nat) : Word :=
  .bin .add addr (byteBias width addr (byteBase + i) layout.regions)

/-- Unwritten bytes have backing value 256. Every cell read by the test is
    initialized, including bytes past the first unwritten byte of the access. -/
def initLoop (atByte : Nat → Word) (i : Nat) : Nat → Bit
  | 0 => .lit w1 1
  | n + 1 =>
    let present := Scalar.cmp .ne (.read (atByte i)) (num 256)
    if n = 0 then present else .bin .and present (initLoop atByte (i + 1) n)

def initialized (layout : MemoryLayout) (byteBase width : Nat) (addr : Word) : Bit :=
  initLoop (byteAddr layout byteBase width addr) 0 width

def shiftByte (op : BinOp) (value : Word) (amount : Nat) : Word :=
  if amount = 0 then value else .bin op value (num amount)

def assembleWord (atByte : Nat → Word) (width : Nat) (endian : Endian)
    (i remaining : Nat) (acc : Word) : Word :=
  match remaining with
  | 0 => acc
  | n + 1 =>
    let bits := shiftByte .shl (.read (atByte i)) (byteShift endian width i)
    assembleWord atByte width endian (i + 1) n (.bin .or acc bits)

def loadWord (layout : MemoryLayout) (byteBase width : Nat) (endian : Endian)
    (addr : Word) : Word :=
  assembleWord (byteAddr layout byteBase width addr) width endian 0 width (num 0)

def scatter (atByte : Nat → Word) (width : Nat) (endian : Endian)
    (value : Word) (i : Nat) : Nat → List Write
  | 0 => []
  | n + 1 =>
    let bits := shiftByte .lshr value (byteShift endian width i)
    (atByte i, .bin .and bits (num 255)) :: scatter atByte width endian value (i + 1) n

def storeWord (layout : MemoryLayout) (byteBase width : Nat) (endian : Endian)
    (addr value : Word) : List Write :=
  scatter (byteAddr layout byteBase width addr) width endian value 0 width

end Silmaril.Machine.BNIL.VeIR.Plan
