module

public import Silmaril.Machine.Page.Packed.Defs
public import Silmaril.Machine.Page.Thms
public import Silmaril.Prelude.PackedNat.Log.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms
import Init.Omega

/-! Proofs for `Silmaril.Machine.Page.Packed.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Machine.Page.Packed

open Silmaril Silmaril.Machine.Page

theorem read_branch {h : Nat} (l r : Page h) (i : Nat) :
    (Page.branch l r).read i = if i < 2 ^ h then l.read i else r.read (i - 2 ^ h) := rfl

theorem getByte_toPacked : ∀ {h : Nat} (p : Page h) {i : Nat}, i < 2 ^ h →
    p.toPacked.getByte i = p.read i
  | h, .uniform b, i, hi => by
    rw [Page.toPacked, PackedLog.getByte_uniform b hi, read_uniform]
  | _, .branch l r, i, hi => by
    rw [Page.toPacked, PackedLog.getByte_join, read_branch]
    rw [Nat.pow_succ] at hi
    split
    · exact getByte_toPacked l (by omega)
    · exact getByte_toPacked r (by omega)

theorem getByte_eq_zero_of_le {h : Nat} (x : PackedLog h) {i : Nat} (hi : 2 ^ h ≤ i) :
    x.getByte i = 0 :=
  PackedNat.getByte_eq_zero x (by omega)

theorem read_ofPacked : ∀ (h : Nat) (x : PackedLog h) {i : Nat}, i < 2 ^ h →
    (Page.ofPacked h x).read i = x.getByte i
  | 0, x, i, hi => by
    rw [show i = 0 by rw [Nat.pow_zero] at hi; omega]; rfl
  | h + 1, x, i, hi => by
    rw [Page.ofPacked]
    by_cases hl : i < 2 ^ h
    · rw [read_mkBranch_left _ _ _ hl, read_ofPacked h _ hl, PackedLog.getByte_low x hl]
    · rw [Nat.pow_succ] at hi
      rw [read_mkBranch_right _ _ _ (by omega), read_ofPacked h _ (by omega),
        PackedLog.getByte_high, Nat.add_sub_cancel' (by omega)]

/-- Two packed values of height `h` are equal when their first `2 ^ h` bytes are. -/
theorem ext_getByte {h : Nat} {x y : PackedLog h} (hxy : ∀ i, i < 2 ^ h → x.getByte i = y.getByte i) :
    x = y :=
  PackedNat.ext_getByte fun i => by
    by_cases hi : i < 2 ^ h
    · exact hxy i hi
    · rw [getByte_eq_zero_of_le x (by omega), getByte_eq_zero_of_le y (by omega)]

theorem toPacked_ofPacked (h : Nat) (x : PackedLog h) : (Page.ofPacked h x).toPacked = x :=
  ext_getByte fun i hi => by rw [getByte_toPacked _ hi, read_ofPacked h x hi]

theorem toPacked_eq_toPacked_iff {h : Nat} (p q : Page h) :
    p.toPacked = q.toPacked ↔ ∀ i, i < 2 ^ h → p.read i = q.read i :=
  ⟨fun e i hi => by rw [← getByte_toPacked p hi, ← getByte_toPacked q hi, e],
    fun e => ext_getByte fun i hi => by rw [getByte_toPacked p hi, getByte_toPacked q hi, e i hi]⟩

theorem width_div {h : Nat} : 8 * 2 ^ h / 8 = 2 ^ h := by omega

theorem toPacked_update {h : Nat} (p : Page h) {i : Nat} (hi : i < 2 ^ h) (v : UInt8) :
    (p.update i v).toPacked = p.toPacked.setByte ⟨i, by omega⟩ v :=
  ext_getByte fun j hj => by
    rw [getByte_toPacked _ hj]
    by_cases hij : i = j
    · subst hij
      rw [read_update_eq p i hi v]
      exact (PackedNat.getByte_setByte_self p.toPacked ⟨i, by omega⟩ v).symm
    · rw [read_update_ne p i j hi hj hij v, PackedNat.getByte_setByte_of_ne _ (i := ⟨i, _⟩) hij,
        getByte_toPacked p hj]

theorem toPacked_compose {h : Nat} (l r : Page h) :
    (Page.compose l r).toPacked = PackedLog.join l.toPacked r.toPacked :=
  ext_getByte fun i hi => by
    rw [getByte_toPacked _ hi, PackedLog.getByte_join, Page.compose]
    rw [Nat.pow_succ] at hi
    split
    · rename_i hl; rw [read_mkBranch_left _ _ _ hl, getByte_toPacked _ hl]
    · rename_i hl
      rw [read_mkBranch_right _ _ _ (by omega), getByte_toPacked _ (by omega)]

theorem toPacked_left {h : Nat} (p : Page (h + 1)) :
    p.left.toPacked = PackedLog.low p.toPacked :=
  ext_getByte fun i hi => by
    rw [getByte_toPacked _ hi, PackedLog.getByte_low _ hi, read_left p i hi,
      getByte_toPacked _ (by rw [Nat.pow_succ]; omega)]

theorem toPacked_right {h : Nat} (p : Page (h + 1)) :
    p.right.toPacked = PackedLog.high p.toPacked :=
  ext_getByte fun i hi => by
    have e := read_right p (2 ^ h + i) (Nat.le_add_right _ _)
    rw [Nat.add_sub_cancel_left] at e
    rw [getByte_toPacked _ hi, PackedLog.getByte_high, e,
      getByte_toPacked _ (by rw [Nat.pow_succ]; omega)]

theorem toPacked_xor {h : Nat} (p q : Page h) :
    (Page.xor p q).toPacked = p.toPacked ^^^ q.toPacked :=
  ext_getByte fun i hi => by
    rw [getByte_toPacked _ hi, read_xor, PackedNat.getByte_xor, getByte_toPacked _ hi,
      getByte_toPacked _ hi]

theorem toPacked_zero (h : Nat) : (Page.zero : Page h).toPacked = 0 :=
  PackedLog.uniform_zero h

theorem ofPacked_zero : ∀ h : Nat, Page.ofPacked h 0 = Page.zero
  | 0 => congrArg Page.uniform (PackedNat.getByte_zero 0)
  | h + 1 => by rw [Page.ofPacked, PackedLog.low_zero, PackedLog.high_zero, ofPacked_zero h]; rfl

theorem getElem?_toListLE_toPacked {h : Nat} (p : Page h) {i : Nat} (hi : i < 2 ^ h) :
    p.toPacked.toListLE[i]? = some (p.read i) := by
  rw [PackedNat.getElem?_toListLE _ (by omega), getByte_toPacked p hi]

theorem toListLE_toPacked {h : Nat} (p : Page h) :
    p.toPacked.toListLE = (List.range (2 ^ h)).map p.read := by
  apply List.ext_getElem
  · rw [PackedNat.length_toListLE, List.length_map, List.length_range]; omega
  · intro i h1 h2
    rw [PackedNat.getElem_toListLE, List.getElem_map, List.getElem_range,
      getByte_toPacked p (by simpa using h2)]

theorem read_ofPacked_of_ofListLE? {h : Nat} {bs : List UInt8} {x : PackedLog h}
    (hx : PackedNat.ofListLE? bs = some x) {i : Nat} (hi : i < 2 ^ h) :
    (Page.ofPacked h x).read i = bs[i]?.getD 0 := by
  rw [read_ofPacked h x hi, PackedNat.getByte_of_ofListLE? hx]

end Silmaril.Proofs.Machine.Page.Packed
