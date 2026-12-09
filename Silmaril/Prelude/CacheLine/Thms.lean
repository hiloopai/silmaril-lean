module

public import Silmaril.Prelude.CacheLine.Defs
public import Silmaril.Prelude.Sector.Digits.Thms
import Silmaril.Proofs.Prelude.CacheLine.Basic
import Silmaril.Proofs.Prelude.CacheLine.Lanes

/-! # Cache lines: theorems

Extensionality and bounds; the checked and wrapping constructors; the little-endian byte views and
their round trips; byte access; the two-halves pack/split (`ofHalves`/`halves`) and its byte
layout; the `BitVec 512` equivalence; lanes of any width dividing 512 (extraction, update,
construction, map/zip, extensionality); the whole-value operations against `BitVec 512`; and the
lane behaviour of bitwise operations. Longer proofs are in
`Silmaril.Proofs.Prelude.CacheLine.Basic` and `Silmaril.Proofs.Prelude.CacheLine.Lanes`.

**Whole-value versus lane arithmetic.** `+`, `-`, `*`, `-a` agree with `BitVec 512`
(`toBitVec_add`, …) and carry across lanes; `laneAdd W`, `laneSub W`, `laneMul W` compute each lane
independently (`getLane_laneAdd`, …). Bitwise operations are the same both ways
(`getLane_and`, `getLane_or`, `getLane_xor`). `Silmaril.Prelude.CacheLine.Tests` shows a case where
`a + b` and `laneAdd LaneWidth.b8 a b` differ.
-/

set_option exponentiation.threshold 512

@[expose] public section

namespace Silmaril.CacheLine

open Silmaril.KBytes

/-! ## Extensionality and bounds -/

@[ext] theorem ext {s t : CacheLine} (h : s.val = t.val) : s = t := by
  cases s; cases t; cases h; rfl

theorem val_injective : Function.Injective val := fun _ _ => ext

/-- The bound in bytes: `2 ^ 512 = 256 ^ 64`. -/
theorem two_pow_512 : (2 : Nat) ^ 512 = 256 ^ 64 := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

theorem val_lt (l : CacheLine) : l.val < 256 ^ 64 := two_pow_512 ▸ l.isLt

/-! ## Constructors -/

@[simp] theorem zero_val : zero.val = 0 := rfl

@[simp] theorem ofNatLt_val (n : Nat) (h : n < 2 ^ 512) : (ofNatLt n h).val = n := rfl

@[simp] theorem ofNatWrap_val (n : Nat) : (ofNatWrap n).val = n % 2 ^ 512 := rfl

theorem ofNatWrap_val_of_lt {n : Nat} (h : n < 2 ^ 512) : (ofNatWrap n).val = n :=
  Nat.mod_eq_of_lt h

@[simp] theorem ofNatWrap_val_self (l : CacheLine) : ofNatWrap l.val = l :=
  ext (ofNatWrap_val_of_lt l.isLt)

theorem ofNat?_eq_some_iff (n : Nat) (l : CacheLine) : ofNat? n = some l ↔ l.val = n :=
  Proofs.Prelude.CacheLine.ofNat?_eq_some_iff n l

theorem ofNat?_eq_none_iff (n : Nat) : ofNat? n = none ↔ 2 ^ 512 ≤ n := by
  unfold ofNat?; split <;> simp_all

@[simp] theorem ofNat?_val (l : CacheLine) : ofNat? l.val = some l :=
  (ofNat?_eq_some_iff _ _).mpr rfl

/-! ## Bytes -/

theorem length_toListLE (l : CacheLine) : (toListLE l).length = 64 := length_unpack _ _

/-- The bytes read back as the value: `toListLE` loses nothing. -/
theorem leVal_toListLE (l : CacheLine) : leVal (toListLE l) = l.val := by
  rw [toListLE, leVal_unpack, Nat.mod_eq_of_lt l.val_lt]

theorem toListLE_injective : Function.Injective toListLE := fun s t h => by
  ext; rw [← leVal_toListLE s, ← leVal_toListLE t, h]

theorem toList_toBytesLE (l : CacheLine) : (toBytesLE l).toList = toListLE l :=
  Proofs.Prelude.CacheLine.toList_toBytesLE l

theorem ofBytesLE_val (v : Vector UInt8 64) : (ofBytesLE v).val = leVal v.toList :=
  ofNatWrap_val_of_lt (two_pow_512 ▸ (by simpa using Base256.leVal_lt v.toList))

@[simp] theorem ofBytesLE_toBytesLE (l : CacheLine) : ofBytesLE (toBytesLE l) = l := by
  ext; rw [ofBytesLE_val, toList_toBytesLE, leVal_toListLE]

@[simp] theorem toBytesLE_ofBytesLE (v : Vector UInt8 64) : toBytesLE (ofBytesLE v) = v :=
  Proofs.Prelude.CacheLine.toBytesLE_ofBytesLE v

theorem ofListLE?_eq_some_iff (bs : List UInt8) (l : CacheLine) :
    ofListLE? bs = some l ↔ toListLE l = bs :=
  Proofs.Prelude.CacheLine.ofListLE?_eq_some_iff bs l

/-- The checked byte constructor inverts `toListLE`. -/
@[simp] theorem ofListLE?_toListLE (l : CacheLine) : ofListLE? (toListLE l) = some l :=
  (ofListLE?_eq_some_iff _ _).mpr rfl

theorem ofListLE?_eq_none_iff (bs : List UInt8) : ofListLE? bs = none ↔ bs.length ≠ 64 := by
  unfold ofListLE?; split <;> simp_all

/-- Byte `i` of `getByte` is byte `i` of `toListLE`. -/
theorem getByte_eq (l : CacheLine) (i : Fin 64) (h : i.val < (toListLE l).length) :
    getByte l i = (toListLE l)[i.val] :=
  (Base256.getElem_unpack 64 l.val i.val h).symm

/-! ## Halves: two 256-bit values, low half first -/

@[simp] theorem ofHalves_val (lo hi : BitVec 256) :
    (ofHalves lo hi).val = lo.toNat + 2 ^ 256 * hi.toNat := rfl

@[simp] theorem halves_ofHalves (lo hi : BitVec 256) : (ofHalves lo hi).halves = (lo, hi) :=
  Proofs.Prelude.CacheLine.halves_ofHalves lo hi

@[simp] theorem ofHalves_halves (l : CacheLine) : ofHalves l.halves.1 l.halves.2 = l :=
  Proofs.Prelude.CacheLine.ofHalves_halves l

/-- **Byte layout of the pack**: bytes `0 … 31` are the little-endian bytes of `lo`, bytes
`32 … 63` those of `hi`. -/
theorem toListLE_ofHalves (lo hi : BitVec 256) :
    toListLE (ofHalves lo hi) = unpack 32 lo.toNat ++ unpack 32 hi.toNat :=
  Proofs.Prelude.CacheLine.toListLE_ofHalves lo hi

/-! ## `BitVec 512` -/

@[simp] theorem toBitVec_toNat (l : CacheLine) : l.toBitVec.toNat = l.val := rfl

@[simp] theorem ofBitVec_toBitVec (l : CacheLine) : ofBitVec l.toBitVec = l := rfl

@[simp] theorem toBitVec_ofBitVec (b : BitVec 512) : (ofBitVec b).toBitVec = b := rfl

/-! ## `BitVec 512` operations -/

theorem toBitVec_and (a b : CacheLine) : (a &&& b).toBitVec = a.toBitVec &&& b.toBitVec :=
  Proofs.Prelude.CacheLine.toBitVec_and a b
theorem toBitVec_or (a b : CacheLine) : (a ||| b).toBitVec = a.toBitVec ||| b.toBitVec :=
  Proofs.Prelude.CacheLine.toBitVec_or a b
theorem toBitVec_xor (a b : CacheLine) : (a ^^^ b).toBitVec = a.toBitVec ^^^ b.toBitVec :=
  Proofs.Prelude.CacheLine.toBitVec_xor a b
theorem toBitVec_not (a : CacheLine) : (~~~a).toBitVec = ~~~a.toBitVec :=
  Proofs.Prelude.CacheLine.toBitVec_not a
theorem toBitVec_shiftLeft (a : CacheLine) (n : Nat) : (a <<< n).toBitVec = a.toBitVec <<< n :=
  Proofs.Prelude.CacheLine.toBitVec_shiftLeft a n
theorem toBitVec_shiftRight (a : CacheLine) (n : Nat) : (a >>> n).toBitVec = a.toBitVec >>> n :=
  Proofs.Prelude.CacheLine.toBitVec_shiftRight a n
/-- Whole-value addition: `BitVec 512` addition, carrying across every lane boundary. -/
theorem toBitVec_add (a b : CacheLine) : (a + b).toBitVec = a.toBitVec + b.toBitVec :=
  Proofs.Prelude.CacheLine.toBitVec_add a b
theorem toBitVec_sub (a b : CacheLine) : (a - b).toBitVec = a.toBitVec - b.toBitVec :=
  Proofs.Prelude.CacheLine.toBitVec_sub a b
theorem toBitVec_mul (a b : CacheLine) : (a * b).toBitVec = a.toBitVec * b.toBitVec :=
  Proofs.Prelude.CacheLine.toBitVec_mul a b
theorem toBitVec_neg (a : CacheLine) : (-a).toBitVec = -a.toBitVec :=
  Proofs.Prelude.CacheLine.toBitVec_neg a

/-- `toBitVec` is injective, so every law of `BitVec 512` transfers. -/
theorem toBitVec_injective : Function.Injective toBitVec := fun a b h => by
  rw [← ofBitVec_toBitVec a, ← ofBitVec_toBitVec b, h]

/-! ## Lanes -/

/-- A cache line is exactly `count` lanes: `bits * count = 512`. -/
theorem LaneWidth.bits_mul_count (W : LaneWidth) : W.bits * W.count = 512 :=
  Proofs.Prelude.CacheLine.count_mul W

theorem toNat_getLane (W : LaneWidth) (l : CacheLine) (i : Fin W.count) :
    (getLane W l i).toNat = (l.val >>> (W.bits * i.val)) % 2 ^ W.bits :=
  Proofs.Prelude.CacheLine.toNat_getLane W l i

/-- Lanes of one width determine the cache line. -/
theorem ext_lane (W : LaneWidth) {a b : CacheLine} (h : ∀ i, getLane W a i = getLane W b i) : a = b :=
  Proofs.Prelude.CacheLine.ext_lane W h

@[simp] theorem getLane_setLane_self (W : LaneWidth) (l : CacheLine) (i : Fin W.count) (x : BitVec W.bits) :
    getLane W (setLane W l i x) i = x :=
  Proofs.Prelude.CacheLine.getLane_setLane_self W l i x

theorem getLane_setLane_of_ne (W : LaneWidth) (l : CacheLine) {i k : Fin W.count} (h : i ≠ k)
    (x : BitVec W.bits) : getLane W (setLane W l i x) k = getLane W l k :=
  Proofs.Prelude.CacheLine.getLane_setLane_of_ne W l h x

@[simp] theorem setLane_getLane (W : LaneWidth) (l : CacheLine) (i : Fin W.count) :
    setLane W l i (getLane W l i) = l :=
  Proofs.Prelude.CacheLine.setLane_getLane W l i

@[simp] theorem setLane_setLane (W : LaneWidth) (l : CacheLine) (i : Fin W.count) (x y : BitVec W.bits) :
    setLane W (setLane W l i x) i y = setLane W l i y :=
  Proofs.Prelude.CacheLine.setLane_setLane W l i x y

@[simp] theorem getLane_ofLanes (W : LaneWidth) (f : Fin W.count → BitVec W.bits) (i : Fin W.count) :
    getLane W (ofLanes W f) i = f i :=
  Proofs.Prelude.CacheLine.getLane_ofLanes W f i

@[simp] theorem ofLanes_getLane (W : LaneWidth) (l : CacheLine) : ofLanes W (getLane W l) = l :=
  Proofs.Prelude.CacheLine.ofLanes_getLane W l

@[simp] theorem getLane_mapLanes (W : LaneWidth) (g : BitVec W.bits → BitVec W.bits) (l : CacheLine)
    (i : Fin W.count) : getLane W (mapLanes W g l) i = g (getLane W l i) :=
  Proofs.Prelude.CacheLine.getLane_mapLanes W g l i

@[simp] theorem getLane_zipLanes (W : LaneWidth) (g : BitVec W.bits → BitVec W.bits → BitVec W.bits)
    (a b : CacheLine) (i : Fin W.count) :
    getLane W (zipLanes W g a b) i = g (getLane W a i) (getLane W b i) :=
  Proofs.Prelude.CacheLine.getLane_zipLanes W g a b i

/-- Lane-wise addition: each lane is the `BitVec W.bits` sum of the two lanes, with no carry in or
out of the lane. -/
@[simp] theorem getLane_laneAdd (W : LaneWidth) (a b : CacheLine) (i : Fin W.count) :
    getLane W (laneAdd W a b) i = getLane W a i + getLane W b i :=
  getLane_zipLanes W _ a b i

@[simp] theorem getLane_laneSub (W : LaneWidth) (a b : CacheLine) (i : Fin W.count) :
    getLane W (laneSub W a b) i = getLane W a i - getLane W b i :=
  getLane_zipLanes W _ a b i

@[simp] theorem getLane_laneMul (W : LaneWidth) (a b : CacheLine) (i : Fin W.count) :
    getLane W (laneMul W a b) i = getLane W a i * getLane W b i :=
  getLane_zipLanes W _ a b i

/-- Bitwise operations act lane by lane, at every width. -/
@[simp] theorem getLane_and (W : LaneWidth) (a b : CacheLine) (i : Fin W.count) :
    getLane W (a &&& b) i = getLane W a i &&& getLane W b i :=
  Proofs.Prelude.CacheLine.getLane_and W a b i

@[simp] theorem getLane_or (W : LaneWidth) (a b : CacheLine) (i : Fin W.count) :
    getLane W (a ||| b) i = getLane W a i ||| getLane W b i :=
  Proofs.Prelude.CacheLine.getLane_or W a b i

@[simp] theorem getLane_xor (W : LaneWidth) (a b : CacheLine) (i : Fin W.count) :
    getLane W (a ^^^ b) i = getLane W a i ^^^ getLane W b i :=
  Proofs.Prelude.CacheLine.getLane_xor W a b i

/-- The two halves are the 256-bit lanes. -/
theorem halves_eq_lanes (l : CacheLine) :
    l.halves = (getLane LaneWidth.b256 l ⟨0, by decide⟩, getLane LaneWidth.b256 l ⟨1, by decide⟩) :=
  Proofs.Prelude.CacheLine.halves_eq_lanes l

/-- Bytes are the 8-bit lanes. -/
theorem toNat_getByte (l : CacheLine) (i : Fin 64) :
    (getByte l i).toNat = (getLane LaneWidth.b8 l ⟨i.val, by show i.val < 512 / 8; omega⟩).toNat :=
  Proofs.Prelude.CacheLine.toNat_getByte l i

/-! ## `Packed512` -/

@[simp] theorem val_toPacked (l : CacheLine) : l.toPacked.val = l.val := rfl
@[simp] theorem val_ofPacked (x : Packed512) : (ofPacked x).val = x.val := rfl
@[simp] theorem ofPacked_toPacked (l : CacheLine) : ofPacked l.toPacked = l := rfl
@[simp] theorem toPacked_ofPacked (x : Packed512) : (ofPacked x).toPacked = x := rfl

/-- The bytes agree: both are the 64 little-endian bytes of `val`. -/
theorem toListLE_toPacked (l : CacheLine) : l.toPacked.toListLE = l.toListLE := rfl

/-- The `BitVec 512` views agree. -/
theorem toBitVec_toPacked (l : CacheLine) : l.toPacked.toBitVec = l.toBitVec := rfl

/-- The bitwise operations commute with the bridge. -/
theorem toPacked_xor (a b : CacheLine) : (a ^^^ b).toPacked = a.toPacked ^^^ b.toPacked := rfl
theorem toPacked_and (a b : CacheLine) : (a &&& b).toPacked = a.toPacked &&& b.toPacked := rfl
theorem toPacked_or (a b : CacheLine) : (a ||| b).toPacked = a.toPacked ||| b.toPacked := rfl

end Silmaril.CacheLine
