module

public import Silmaril.X86.Intrinsics.AMX.Tile
public import Silmaril.Numeric.Float.Instances
public import Silmaril.Numeric.LowPrecision.Casts

/-! AMX-INT8, AMX-BF16 and AMX-FP16 cell arithmetic. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.AMX

open Numeric (Signedness)

theorem octets : Datatype.Packed 32 8 := ⟨by decide, by decide⟩
theorem halves : Datatype.Packed 32 16 := ⟨by decide, by decide⟩

def byteValue (s : Signedness) (x : Word) (i : Fin 4) : Int :=
  Numeric.Integer.toInt (format := ⟨8, s, by decide⟩) ⟨octets.get x i⟩

def groupSum (sa sb : Signedness) (xy : Word × Word) : Int :=
  ((List.finRange 4).map fun i => byteValue sa xy.1 i * byteValue sb xy.2 i).sum

/-- Modular dword accumulation. Neither products nor the accumulator saturate. -/
def intCell (sa sb : Signedness) : Cell := fun d xs =>
  xs.foldl (fun acc xy => acc + BitVec.ofInt 32 (groupSum sa sb xy)) d

def tdpbssd := dot (intCell .signed .signed)
def tdpbsud := dot (intCell .signed .unsigned)
def tdpbusd := dot (intCell .unsigned .signed)
def tdpbuud := dot (intCell .unsigned .unsigned)

inductive Input where
  | bf16 | fp16
  deriving DecidableEq, Repr

/-- Fixed FP32 control. No architectural state or flags are read or written. -/
def fp32 : Numeric.Float.Profile :=
  .x86SSE { denormalsAreZeros := true, flushToZero := true }

/-- Deterministic NaN priority for the reference calculation. -/
def priority : Numeric.Float.FmaNaNRule :=
  ⟨[.multiplicand1, .multiplicand2, .addend], false, false⟩

/-- BF16 becomes the high half of a single before DAZ. FP16 conversion
preserves subnormal inputs, which widen to normal singles. -/
def widen (fmt : Input) (x : BitVec 16) : Word :=
  match fmt with
  | .bf16 => x ++ 0#16
  | .fp16 => ((Numeric.Float.Profile.x86SSE {}).convert Numeric.LowPrecision.binary16CoreFormat
      .binary32 .nearestTiesToEven x).value

def add32 (x y : Word) : Word := (fp32.add .binary32 .nearestTiesToEven x y).value

def step (fmt : Input) (lane : Fin 2) (acc : Word) (xy : Word × Word) : Word :=
  (fp32.fmaWith .binary32 priority .nearestTiesToEven
    (widen fmt (halves.get xy.1 lane)) (widen fmt (halves.get xy.2 lane)) acc).value

def stepPair (fmt : Input) (acc xy : Word × Word) : Word × Word :=
  (step fmt 0 acc.1 xy, step fmt 1 acc.2 xy)

def floatCell (fmt : Input) : Cell := fun d xs =>
  let sums := xs.foldl (stepPair fmt) (0, 0)
  add32 d (add32 sums.1 sums.2)

def tdpbf16ps := dot (floatCell .bf16)
def tdpfp16ps := dot (floatCell .fp16)

end Silmaril.X86.Intrinsics.AMX
