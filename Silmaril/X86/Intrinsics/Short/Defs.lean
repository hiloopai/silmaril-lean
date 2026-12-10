module

public import Silmaril.X86.Intrinsics.Convert.Defs

/-! BF16 and complex binary16 register forms. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.Short

open Numeric.Ieee754

/-- The BF16 instructions flush subnormals with sign regardless of the
supplied environment. This rule is local to this family. -/
def flush (x : Binary32) : Binary32 :=
  if x.fields.exp == 0 then ⟨x.bits &&& 0x80000000⟩ else x

def toBF (x : Binary32) : BFloat16 :=
  (FP.ofOutcome .bfloat16 (Std.Isa.x86SSE.convert Std.Interchange.binary32.encoding
    Std.Interchange.bfloat16.encoding .nearestTiesToEven (flush x).fields)).value

def fromBF (x : BFloat16) : Binary32 := ⟨x.bits ++ 0#16⟩

def narrow (src dst : Width) (x : BitVec src.bits) (old : BitVec dst.bits) (m : Mask := .all) :=
  let p := FP.ps src
  let q := Words.ofWidth dst .word
  (Convert.run p.lanes q.lanes .packed 0 old m true fun i =>
    .pure (toBF (p.read x i)).bits).value

/-- VCVTNE2PS2BF16 puts the second source in the low half of the entire image. -/
def narrowTwo (w : Width) (x y old : BitVec w.bits) (m : Mask := .all) :=
  let p := Words.ofWidth w .dword
  let n := w.bits / 32
  (Words.ofWidth w .word).write m old fun i =>
    (toBF ⟨p.pick (if i.val < n then y else x) (i.val % n)⟩).bits

def bfStep (d : Binary32) (x y : BFloat16) : Binary32 :=
  let a := flush (fromBF x)
  let b := flush (fromBF y)
  flush (FP.Fused.madd.eval .o231 .nearestTiesToEven 0 (flush d) a b).value

/-- VDPBF16PS accumulates high first, then low. Both steps use RNE with
DAZ/FTZ and neither step reports exceptions. -/
def dotBF (w : Width) (d x y : BitVec w.bits) (m : Mask := .all) :=
  let p := FP.ps w
  let get := fun z i => (⟨(Words.ofWidth w .word).pick z i⟩ : BFloat16)
  p.run .packed d d m false fun i =>
    let j := 2 * i.val
    let hi := bfStep (p.read d i) (get x (j + 1)) (get y (j + 1))
    .pure (bfStep hi (get x j) (get y j))

/-- A complex multiply has two deliveries per component. Conjugation
negates the imaginary part of the second source. -/
def part (accumulate conjugate imag : Bool) (rc : RoundingMode)
    (d xr xi yr yi : Binary16) : Result Binary16 :=
  let a := if imag then xi else xr
  let b := if imag then xr else xi
  let first := if accumulate then FP.Fused.madd.eval .o231 rc 0 d a yr
    else FP.Op.mul.eval rc a yr
  let op := if imag == conjugate then FP.Fused.nmadd else FP.Fused.madd
  first.bind fun tmp => op.eval .o231 rc 0 tmp b yi

def complexPair (accumulate conjugate : Bool) (rc : RoundingMode)
    (d x y : BitVec 32) : Result (BitVec 32) :=
  let lo := fun (z : BitVec 32) => (⟨z.setWidth 16⟩ : Binary16)
  let hi := fun (z : BitVec 32) => (⟨z.extractLsb' 16 16⟩ : Binary16)
  let re := part accumulate conjugate false rc (lo d) (lo x) (hi x) (lo y) (hi y)
  let im := part accumulate conjugate true rc (hi d) (lo x) (hi x) (lo y) (hi y)
  ⟨im.value.bits ++ re.value.bits, re.flags.union im.flags⟩

/-- One mask bit, one result and one flag union per dword. Scalar
forms copy the first source above the low pair. -/
def complex (w : Width) (accumulate conjugate : Bool) (rc : Rounding)
    (d x y : BitVec w.bits) (form : Form w.bits := .packed) (m : Mask := .all) :=
  let p := (Words.ofWidth w .dword).lanes
  Convert.run p p form x d m rc.sae fun i =>
    complexPair accumulate conjugate rc.mode (p.get d i) (p.get x i) (p.get y i)

end Silmaril.X86.Intrinsics.Short
