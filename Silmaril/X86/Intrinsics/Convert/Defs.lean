module

public import Silmaril.X86.Intrinsics.Permute.Defs

/-! Register conversions. Source and destination images can have different widths. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.Convert

open Datatype Numeric Numeric.Ieee754

/-- ROUND and F16C CVTPS2PH. Bit 2 selects the supplied direction. -/
def direction (imm : BitVec 8) (supplied : RoundingMode) : RoundingMode :=
  if imm.getLsbD 2 then supplied
  else match imm.toNat % 4 with
    | 0 => .nearestTiesToEven
    | 1 => .towardNegative
    | 2 => .towardPositive
    | _ => .towardZero

variable {src dst a b : Nat} {F G : Std.Interchange} {u v : WordSize}

/-- ROUND suppresses precision only when bit 3 is set. -/
def integral (p : FP dst F) (imm : BitVec 8) (rc : RoundingMode) (x y : BitVec dst)
    (form : Form dst := .packed) :=
  p.run form x x .all false fun i =>
    FP.ofOutcome F (Std.Isa.x86SSE.roundToIntegral F.encoding (direction imm rc)
      (!imm.getLsbD 3) (p.read y i).fields)

/-- Packed slots past the source count clear even when merging. Scalar upper
slots instead copy the designated source, independently of the mask. -/
def lane (p : Packed src a) (q : Packed dst b) (form : Form dst)
    (upper old : BitVec dst) (m : Mask) (sae : Bool)
    (f : p.Index → Result (BitVec b)) (i : q.Index) : Result (BitVec b) :=
  if form.copies i.val then .pure (q.get upper i)
  else if h : i.val < src / a then
    if m.active i.val then
      let r := f ⟨i.val, h⟩
      if sae then .pure r.value else r
    else .pure (m.fallback (q.get old i))
  else .pure 0

def run (p : Packed src a) (q : Packed dst b) (form : Form dst)
    (upper old : BitVec dst) (m : Mask) (sae : Bool)
    (f : p.Index → Result (BitVec b)) : Output dst (dst / b) :=
  let r := lane p q form upper old m sae f
  ⟨q.pack fun i => (r i).value, fun i => (r i).flags⟩

/-- SAE without a direction override is available on some exact widenings. -/
def fp (p : FP src F) (q : FP dst G) (rc : Rounding) (x : BitVec src)
    (form : Form dst := .packed) (upper : BitVec dst := 0) (old : BitVec dst := 0)
    (m : Mask := .all) (sae : Bool := false) :=
  run p.lanes q.lanes form upper old m (rc.sae || sae) fun i =>
    (FP.ofOutcome G (Std.Isa.x86SSE.convert F.encoding G.encoding rc.mode
      (p.read x i).fields)).map Binary.bits

def fromInt (p : Words src u) (q : FP dst G) (sg : Signedness) (rc : Rounding)
    (x : BitVec src) (form : Form dst := .packed) (upper : BitVec dst := 0) (old : BitVec dst := 0)
    (m : Mask := .all) :=
  run p.lanes q.lanes form upper old m rc.sae fun i =>
    (Binary.ofIntWith (F := G) rc.mode (p.read sg x i).toInt).map Binary.bits

def toInteger (v : WordSize) (sg : Signedness) (mode : RoundingMode) (x : Binary F) :
    Result (BitVec v.bits) :=
  let t := v.format sg
  let r := Binary.toIntWith mode Std.Isa.x86SSE.intPolicy ⟨t.minValue, t.maxValue⟩ true x
  r.map (BitVec.ofInt v.bits)

/-- CVTT forces truncation. Invalid conversion returns the x86 integer indefinite. -/
def toInt (p : FP src F) (q : Words dst v) (sg : Signedness) (trunc : Bool)
    (rc : Rounding) (x : BitVec src) (old : BitVec dst := 0) (m : Mask := .all)
    (sae : Bool := false) :=
  run p.lanes q.lanes .packed 0 old m (rc.sae || sae) fun i =>
    toInteger v sg (if trunc then .towardZero else rc.mode) (p.read x i)

/-- PMOVSX/ZX, VPMOV truncation and signed/unsigned saturation. -/
def resize (p : Words src u) (q : Words dst v) (sg : Signedness) (saturate : Bool)
    (x : BitVec src) (old : BitVec dst := 0) (m : Mask := .all) : BitVec dst :=
  (run p.lanes q.lanes .packed 0 old m false fun i =>
    let n := (p.read sg x i).toInt
    .pure (if saturate then Words.clamp v sg n else BitVec.ofInt v.bits n)).value

/-- PACK always reads signed inputs, including for PACKUS. The two
tables concatenate separately inside each 128-bit block. -/
def packSat (p : Words src u) (q : Words src v) (sg : Signedness)
    (x y : BitVec src) (old : BitVec src := x) (m : Mask := .all) : BitVec src :=
  let half := 128 / u.bits
  q.write m old fun i =>
    let source := if i.val / half % 2 == 0 then x else y
    let j := i.val / (2 * half) * half + i.val % half
    Words.clamp v sg (p.pick source j).toInt

end Silmaril.X86.Intrinsics.Convert
