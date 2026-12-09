module

public import Silmaril.Prelude.Bits.Packed.Defs
import Init.Omega
import Init.Data.Nat.Bitwise.Lemmas

/-! Proofs for `Silmaril.Prelude.Bits.Packed.Thms`. Every law is proved bit by bit
(`Nat.testBit`): the octet masks (`testBit_rep`), each mask round (`testBit_swap4`, `…2`, `…1`),
their composition (`testBit_brev`), and from it the least-significant-first layout (`LRepr`)
in which windows and concatenation are plain shifts. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.Bits

open Silmaril.KBits.Packed

/-- Close a Boolean goal about positions by linear arithmetic. -/
local macro "bits_arith" : tactic =>
  `(tactic| ((try simp) <;> (try apply Bool.eq_iff_iff.2) <;> (try simp) <;>
    first | omega | (constructor <;> intro <;> omega)))

/-- `(2 ^ (8 * k) - 1) / 255` as a recursion. -/
def ones : Nat → Nat
  | 0 => 0
  | k + 1 => 1 + 256 * ones k

theorem pow_sub_one_eq (k : Nat) : 2 ^ (8 * k) - 1 = 255 * ones k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [Nat.mul_succ, Nat.pow_add]; omega
    have hpos : 0 < 2 ^ (8 * k) := Nat.two_pow_pos _
    simp only [ones]; omega

theorem rep_eq (k m : Nat) : rep k m = m * ones k := by
  simp only [rep, pow_sub_one_eq, Nat.mul_div_cancel_left _ (by decide : 0 < 255)]

theorem testBit_rep (k m j : Nat) (hm : m < 256) :
    (rep k m).testBit j = (decide (j < 8 * k) && m.testBit (j % 8)) := by
  rw [rep_eq]
  induction k generalizing j with
  | zero => simp [ones]
  | succ k ih =>
    have e : m * ones (k + 1) = 2 ^ 8 * (m * ones k) + m := by
      simp only [ones]; rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]; omega
    rw [e, Nat.testBit_two_pow_mul_add _ (by omega)]
    split
    · rename_i h; simp [Nat.mod_eq_of_lt h]; omega
    · rename_i h
      rw [ih]
      have : (j - 8) % 8 = j % 8 := by omega
      rw [this]; congr 1; simp only [decide_eq_decide]; omega

theorem testBit_mask (m : Nat) (P : Nat → Bool) (hm : ∀ r, r < 8 → m.testBit r = P r) (p : Nat) :
    m.testBit (p % 8) = P (p % 8) := hm _ (Nat.mod_lt _ (by decide))

theorem testBit_swap (k s hi lo x j : Nat) (hhi : hi < 256) (hlo : lo < 256) :
    (swap k s hi lo x).testBit j =
      ((x.testBit (s + j) && (decide (s + j < 8 * k) && hi.testBit ((s + j) % 8))) ||
        (decide (j ≥ s) && (x.testBit (j - s) && (decide (j - s < 8 * k) && lo.testBit ((j - s) % 8))))) := by
  simp only [swap, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    testBit_rep _ _ _ hhi, testBit_rep _ _ _ hlo]

theorem testBit_swap4 (k x j : Nat) :
    (swap k 4 0xF0 0x0F x).testBit j =
      (decide (j < 8 * k) && x.testBit (if j % 8 < 4 then j + 4 else j - 4)) := by
  rw [testBit_swap _ _ _ _ _ _ (by decide) (by decide),
    testBit_mask 0xF0 (fun r => decide (4 ≤ r)) (by decide),
    testBit_mask 0x0F (fun r => decide (r < 4)) (by decide)]
  split
  · rw [Nat.add_comm j]
    cases x.testBit (4 + j) <;> cases x.testBit (j - 4) <;> bits_arith
  · cases x.testBit (4 + j) <;> cases x.testBit (j - 4) <;> bits_arith

theorem testBit_swap2 (k x j : Nat) :
    (swap k 2 0xCC 0x33 x).testBit j =
      (decide (j < 8 * k) && x.testBit (if j % 4 < 2 then j + 2 else j - 2)) := by
  rw [testBit_swap _ _ _ _ _ _ (by decide) (by decide),
    testBit_mask 0xCC (fun r => decide (2 ≤ r % 4)) (by decide),
    testBit_mask 0x33 (fun r => decide (r % 4 < 2)) (by decide)]
  split
  · rw [Nat.add_comm j]
    cases x.testBit (2 + j) <;> cases x.testBit (j - 2) <;> bits_arith
  · cases x.testBit (2 + j) <;> cases x.testBit (j - 2) <;> bits_arith

theorem testBit_swap1 (k x j : Nat) :
    (swap k 1 0xAA 0x55 x).testBit j =
      (decide (j < 8 * k) && x.testBit (if j % 2 = 0 then j + 1 else j - 1)) := by
  rw [testBit_swap _ _ _ _ _ _ (by decide) (by decide),
    testBit_mask 0xAA (fun r => decide (r % 2 = 1)) (by decide),
    testBit_mask 0x55 (fun r => decide (r % 2 = 0)) (by decide)]
  split
  · rw [Nat.add_comm j]
    cases x.testBit (1 + j) <;> cases x.testBit (j - 1) <;> bits_arith
  · cases x.testBit (1 + j) <;> cases x.testBit (j - 1) <;> bits_arith

theorem testBit_brev (k v j : Nat) :
    (brev k v).testBit j = (decide (j < 8 * k) && v.testBit (pos j)) := by
  simp only [brev, testBit_swap1, testBit_swap2, testBit_swap4, pos]
  grind

/-! ## Positions -/

theorem pos_pos (j : Nat) : pos (pos j) = j := by unfold pos; omega

theorem pos_lt_mul_eight (j k : Nat) : pos j < 8 * k ↔ j < 8 * k := by unfold pos; omega

theorem lt_of_pos_lt {j w : Nat} (h : pos j < w) : j < 8 * octets w := by
  unfold pos at h; unfold octets; omega

theorem pos_add_aligned (off j : Nat) (h : off % 8 = 0) : pos (off + j) = off + pos j := by
  unfold pos; omega

/-! ## The least-significant-first layout -/

/-- `y` holds the bits `f 0, …, f (w - 1)` least significant first, and nothing else. -/
def LRepr (w : Nat) (f : Nat → Bool) (y : Nat) : Prop :=
  ∀ i, y.testBit i = (decide (i < w) && f i)

theorem lrepr_brev {w k : Nat} {f : Nat → Bool} {x : Nat} (hx : Repr w f x) (hk : w ≤ 8 * k) :
    LRepr w f (brev k x) := by
  intro i
  rw [testBit_brev, hx, pos_pos]
  by_cases h : i < w
  · simp [h, show i < 8 * k by omega]
  · simp [h]

theorem repr_brev {w k : Nat} {f : Nat → Bool} {y : Nat} (hy : LRepr w f y) (hk : w ≤ 8 * k) :
    Repr w f (brev k y) := by
  intro j
  rw [testBit_brev, hy]
  by_cases h : pos j < w
  · have : j < 8 * k := (pos_lt_mul_eight j k).1 (by omega)
    simp [h, this]
  · simp [h]

theorem lrepr_window_brev (v off w K : Nat) (hK : off + w ≤ 8 * K) :
    LRepr w (fun i => pbit v (off + i)) ((brev K v >>> off) % 2 ^ w) := by
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_brev, pbit]
  by_cases h : i < w
  · simp [h, show off + i < 8 * K by omega]
  · simp [h]

theorem lrepr_or_shift {wa wb : Nat} {f g : Nat → Bool} {a b : Nat}
    (ha : LRepr wa f a) (hb : LRepr wb g b) :
    LRepr (wa + wb) (fun i => if i < wa then f i else g (i - wa)) (a ||| (b <<< wa)) := by
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ha i, hb (i - wa)]
  by_cases h : i < wa
  · simp [h, show i < wa + wb by omega, show ¬ wa ≤ i by omega]
  · simp only [h, decide_false, Bool.false_and, Bool.false_or, ite_false]
    by_cases h2 : i < wa + wb
    · simp [h2, show i ≥ wa by omega, show i - wa < wb by omega]
    · simp [h2, show ¬ i - wa < wb by omega]

theorem lrepr_lsbVal : ∀ bs : List Bool, LRepr bs.length (fun i => bs.getD i false) (lsbVal bs)
  | [] => by intro i; simp [lsbVal]
  | b :: bs => by
    intro i
    have e : lsbVal (b :: bs) = 2 ^ 1 * lsbVal bs + (if b then 1 else 0) := by
      simp only [lsbVal]; omega
    rw [e, Nat.testBit_two_pow_mul_add _ (by cases b <;> decide)]
    cases i with
    | zero => cases b <;> simp
    | succ i =>
      simp only [show ¬ i + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel, lrepr_lsbVal bs i]
      simp

/-! ## Canonical values -/

theorem repr_congr {w : Nat} {f g : Nat → Bool} {x : Nat} (hx : Repr w f x)
    (hfg : ∀ i, i < w → f i = g i) : Repr w g x := by
  intro j
  rw [hx j]
  by_cases h : pos j < w
  · simp [h, hfg _ h]
  · simp [h]

theorem repr_unique {w : Nat} {f g : Nat → Bool} {x y : Nat} (hx : Repr w f x) (hy : Repr w g y)
    (hfg : ∀ i, i < w → f i = g i) : x = y :=
  Nat.eq_of_testBit_eq fun j => by rw [hx j, repr_congr hy (fun i h => (hfg i h).symm) j]

theorem pbit_of_repr {w : Nat} {f : Nat → Bool} {x : Nat} (hx : Repr w f x) (i : Nat) :
    pbit x i = (decide (i < w) && f i) := by
  simp only [pbit]; rw [hx, pos_pos]

theorem canonical_of_repr {w : Nat} {f : Nat → Bool} {x : Nat} (hx : Repr w f x) :
    Canonical w x :=
  repr_congr hx fun i h => by rw [pbit_of_repr hx i]; simp [h]

theorem repr_of_canonical {w x : Nat} (hx : Canonical w x) : Repr w (pbit x) x := hx

theorem toList_of_repr {w : Nat} {f : Nat → Bool} {x : Nat} (hx : Repr w f x) :
    toList w x = (List.range w).map f := by
  apply List.ext_getElem (by simp [toList])
  intro i h1 h2
  simp only [toList, List.getElem_map, List.getElem_range]
  rw [pbit_of_repr hx]
  have : i < w := by simpa using h2
  simp [this]

theorem repr_toList {w : Nat} {x : Nat} (hx : Canonical w x) :
    Repr w (fun i => (toList w x).getD i false) x :=
  repr_congr hx fun i h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [toList]; omega)]
    simp [toList]

theorem lt_of_repr {w : Nat} {f : Nat → Bool} {x : Nat} (hx : Repr w f x) :
    x < 2 ^ (8 * octets w) :=
  Nat.lt_pow_two_of_testBit x fun j hj => by
    rw [hx j]
    have : ¬ pos j < w := fun h => by have := lt_of_pos_lt h; omega
    simp [this]

/-! ## Windows, concatenation and lists -/

theorem repr_window (v off w : Nat) : Repr w (fun i => pbit v (off + i)) (window v off w) := by
  unfold window
  split
  · rename_i h
    intro j
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, pbit]
    rw [pos_add_aligned off _ h.1, pos_pos]
    have : (j < w) = (pos j < w) := by apply propext; unfold pos; omega
    by_cases h' : pos j < w
    · simp [h', show j < w by unfold pos at h'; omega]
    · simp [h', show ¬ j < w by unfold pos at h'; omega]
  · exact repr_brev (lrepr_window_brev v off w _ (by unfold octets; omega))
      (by unfold octets; omega)

theorem repr_cat {wa wb : Nat} {f g : Nat → Bool} {a b : Nat} (ha : Repr wa f a)
    (hb : Repr wb g b) :
    Repr (wa + wb) (fun i => if i < wa then f i else g (i - wa)) (cat wa a wb b) := by
  unfold cat
  split
  · rename_i h
    intro j
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ha j]
    by_cases hj : j < wa
    · have : pos j < wa := by unfold pos; omega
      simp [this, show pos j < wa + wb by omega, show ¬ wa ≤ j by omega]
    · have h1 : ¬ pos j < wa := by unfold pos; omega
      have h2 : pos (j - wa) = pos j - wa := by unfold pos; omega
      simp only [h1, decide_false, Bool.false_and, Bool.false_or, hb (j - wa), h2,
        show j ≥ wa by omega, decide_true, Bool.true_and, ite_false]
      by_cases h3 : pos j < wa + wb
      · simp [h3, show pos j - wa < wb by omega]
      · simp [h3, show ¬ pos j - wa < wb by omega]
  · exact repr_brev (lrepr_or_shift (lrepr_brev ha (by unfold octets; omega))
      (lrepr_brev hb (by unfold octets; omega))) (by unfold octets; omega)

theorem repr_ofList (bs : List Bool) : Repr bs.length (fun i => bs.getD i false) (ofList bs) :=
  repr_brev (lrepr_lsbVal bs) (by unfold octets; omega)

theorem toList_ofList (bs : List Bool) : toList bs.length (ofList bs) = bs := by
  rw [toList_of_repr (repr_ofList bs)]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

end Silmaril.Proofs.Prelude.Bits
