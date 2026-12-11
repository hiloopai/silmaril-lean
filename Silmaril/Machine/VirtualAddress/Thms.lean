module

public import Silmaril.Machine.VirtualAddress.Defs
import Silmaril.Proofs.Machine.VirtualAddress.Basic

/-! # Canonicality, exact word checks, widening and the disjoint halves -/

public section

namespace Silmaril.Machine.VirtualAddress

theorem canonical_iff_signExtend (w : Width) (r : UInt64) :
    Canonical w r ↔ (r.toBitVec.setWidth w.bits).signExtend 64 = r.toBitVec :=
  Proofs.canonical_iff_signExtend w r

theorem canonical64 (r : UInt64) : Canonical .w64 r := (Virt64.ofUInt64 r).inRange

theorem low_lt_high {w : Width} {a b : UInt64}
    (ha : InRange w .low a) (hb : InRange w .high b) : a < b := by
  rw [UInt64.lt_iff_toNat_lt]
  cases w <;> simp only [InRange, Width.halfSize, Width.bits] at * <;> omega

theorem high_not_low {w : Width} {r : UInt64} (h : InRange w .high r) :
    ¬InRange w .low r := fun l => Nat.lt_irrefl _ (low_lt_high l h)

theorem low_interior_iff {w : Width} {r : UInt64} (h : InRange w .low r) :
    Endpoints.interior.allows r ↔ r ≠ 0 := by
  have hn : r ≠ -1 := by rintro rfl; cases w <;> exact absurd h (by decide)
  simp [Endpoints.allows, hn]

theorem high_interior_iff {w : Width} {r : UInt64} (h : InRange w .high r) :
    Endpoints.interior.allows r ↔ r ≠ -1 := by
  have hn : r ≠ 0 := by rintro rfl; cases w <;> exact absurd h (by decide)
  simp [Endpoints.allows, hn]

namespace Address

variable {w v : Width} {p : Part} {e : Endpoints}

@[ext] theorem ext {x y : Address w p e} (h : x.raw = y.raw) : x = y := by
  cases x; cases y; cases h; rfl

theorem coe_eq_raw (x : Address w p e) : (x : UInt64) = x.raw := rfl

theorem le_iff_raw (x y : Address w p e) : x ≤ y ↔ x.raw ≤ y.raw := Iff.rfl
theorem lt_iff_raw (x y : Address w p e) : x < y ↔ x.raw < y.raw := Iff.rfl

@[simp] theorem ofUInt64?_raw (x : Address w p e) : ofUInt64? x.raw = some x := by
  simp [ofUInt64?, x.inRange, x.allowed]

theorem ofUInt64?_eq_some_iff (r : UInt64) (x : Address w p e) :
    ofUInt64? r = some x ↔ r = x.raw := by
  constructor
  · unfold ofUInt64?; split <;> simp_all; rintro rfl; rfl
  · rintro rfl; exact ofUInt64?_raw x

theorem ofUInt64?_isSome (r : UInt64) :
    (ofUInt64? r : Option (Address w p e)).isSome ↔ InRange w p r ∧ e.allows r := by
  unfold ofUInt64?; split <;> simp_all

theorem ofUInt64?_eq_none_iff (r : UInt64) :
    (ofUInt64? r : Option (Address w p e)) = none ↔ ¬(InRange w p r ∧ e.allows r) := by
  unfold ofUInt64?; split <;> simp_all

theorem canonical_isSome (r : UInt64) :
    (ofUInt64? r : Option (Address w .both .full)).isSome ↔ Canonical w r := by
  simp [ofUInt64?_isSome, Endpoints.allows]

theorem canonical_eq_none_iff (r : UInt64) :
    (ofUInt64? r : Option (Address w .both .full)) = none ↔ ¬Canonical w r := by
  simp [ofUInt64?_eq_none_iff, Endpoints.allows]

@[simp] theorem raw_toFull (x : Address w p .interior) : x.toFull.raw = x.raw := rfl

@[simp] theorem raw_widen (h : w.halfSize ≤ v.halfSize) (x : Address w p e) :
    (widen h x).raw = x.raw := rfl

@[simp] theorem raw_to57 (x : Address .w48 p e) : x.to57.raw = x.raw := rfl
@[simp] theorem raw_to64 (x : Address .w57 p e) : x.to64.raw = x.raw := rfl

theorem widen_injective (h : w.halfSize ≤ v.halfSize) {x y : Address w p e}
    (heq : widen h x = widen h y) : x = y := ext (congrArg (raw (w := v)) heq)

theorem widen_toFull (h : w.halfSize ≤ v.halfSize) (x : Address w p .interior) :
    widen h x.toFull = (widen h x).toFull := rfl

@[simp] theorem join_split (x : Address w .both e) : join x.split = x := by
  unfold split; split <;> rfl

@[simp] theorem split_join (x : Halves w e) : (join x).split = x := by
  cases x with
  | inl a => simp [split, join, a.inRange]
  | inr a => simp [split, join, high_not_low a.inRange]

theorem raw_join (x : Halves w e) : (join x).raw = x.elim raw raw := by
  cases x <;> rfl

theorem raw_split (x : Address w .both e) : x.split.elim raw raw = x.raw := by
  rw [← raw_join, join_split]

theorem join_widen (h : w.halfSize ≤ v.halfSize) (x : Halves w e) :
    join (x.map (widen h) (widen h)) = widen h (join x) := by
  cases x <;> rfl

theorem split_widen (h : w.halfSize ≤ v.halfSize) (x : Address w .both e) :
    (widen h x).split = x.split.map (widen h) (widen h) := by
  rw [← split_join (x.split.map _ _), join_widen, join_split]

theorem join_toFull (x : Halves w .interior) :
    join (x.map toFull toFull) = (join x).toFull := by cases x <;> rfl

theorem split_toFull (x : Address w .both .interior) :
    x.toFull.split = x.split.map toFull toFull := by
  rw [← split_join (x.split.map _ _), join_toFull, join_split]

theorem join_low_lt_high (x : Address w .low e) (y : Address w .high e) :
    join (.inl x) < join (.inr y) := low_lt_high x.inRange y.inRange

end Address

@[simp] theorem Virt64.raw_ofUInt64 (r : UInt64) : (ofUInt64 r).raw = r := rfl
@[simp] theorem Virt64.ofUInt64_raw (x : Virt64) : ofUInt64 x.raw = x := rfl
@[simp] theorem Virt64.ofUInt64?_eq_some (r : UInt64) :
    ofUInt64? r = some (ofUInt64 r) := Address.ofUInt64?_raw (ofUInt64 r)

@[simp] theorem Virt48.raw_toVirt57 (x : Virt48) : x.toVirt57.raw = x.raw := rfl
@[simp] theorem Virt57.raw_toVirt64 (x : Virt57) : x.toVirt64.raw = x.raw := rfl

theorem Virt48.ofUInt64?_toVirt57 (x : Virt48) :
    ofUInt64? x.toVirt57.raw = some x := Address.ofUInt64?_raw x

theorem Virt57.ofUInt64?_toVirt64 (x : Virt57) :
    ofUInt64? x.toVirt64.raw = some x := Address.ofUInt64?_raw x

end Silmaril.Machine.VirtualAddress
