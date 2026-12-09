module

public import Silmaril.Proofs.Crypto.Blake3.Wide.Round
public import Silmaril.Proofs.Crypto.Blake3.Wide.Spread
public import Silmaril.Proofs.Crypto.Blake3.Swar.Tree
import Mathlib.Tactic

/-! # Parent levels and the chaining-value tree

`cvRowsW k C` holds `k` chaining values as two rows. `cvRows_eq`: the transposition puts the
chaining value of `cvs[brev q s]` in slot `s`. `parents_eq`: one parent level is the parent of
slot `s` and slot `m + s` for every `s < m`. With bit-reversed slots these are the adjacent
pairs of the level (`level_eq`), so `q` levels give the perfect tree (`cvTree_eq`,
`cvTree_root_eq`).
-/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Wide

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Wide
open Silmaril.Crypto.Blake3.Swar (Rows Msg)

/-- `k` chaining values as rows (`c` and `d` zero). -/
def cvRowsW (k : Nat) (C : Nat → CV) : Rows :=
  ⟨wrow k (fun l j => (C j)[l % 4]'(by omega)), wrow k (fun l j => (C j)[4 + l % 4]'(by omega)), 0, 0⟩

theorem cvRowsW_congr {k : Nat} {C D : Nat → CV} (h : ∀ j < k, C j = D j) :
    cvRowsW k C = cvRowsW k D := by
  unfold cvRowsW
  congr 1 <;> apply wrow_congr <;> intro j hj <;> simp only [h j hj]

/-! ## From packed chaining values -/

theorem planeP_four (w : Nat) (P : Nat → Nat) :
    planeP w 4 P = gather w (P 0) (P 1) (P 2) (P 3) := by
  simp only [planeP_succ, planeP_zero, gather_eq]; ring

theorem toNat_ofNat_word (x i : Nat) : (UInt32.ofNat (Swar.word x i)).toNat = Swar.word x i :=
  UInt32.toNat_ofNat_of_lt' (word_lt x i)

theorem scatter_spread (q : Nat) (cvs : List Nat) (hlen : cvs.length = 2 ^ q) :
    scatter q (spread 3 (64 * 2 ^ q)) cvs =
      planeP (64 * 2 ^ q) 8 (fun w => slots (2 ^ q) (fun s => UInt32.ofNat (Swar.word cvs[brev q s]! w))) := by
  have hS : 64 ≤ 64 * 2 ^ q := by have := Nat.one_le_two_pow (n := q); omega
  rw [scatter_eq, hlen]
  simp only [spread_eq 3 hS, planeP_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [slots, toNat_ofNat_word]
  rw [← sum_brev q (fun t => Swar.word cvs[t]! w), Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem cvRows_eq (q : Nat) (cvs : List Nat) (hlen : cvs.length = 2 ^ q) :
    cvRows q cvs = cvRowsW (2 ^ q) (fun s => Swar.cvOfNat cvs[brev q s]!) := by
  unfold cvRows
  simp only [Nat.mul_eq, Nat.sub_eq]
  rw [scatter_spread q cvs hlen]
  set S := 64 * 2 ^ q
  set P := fun w => slots (2 ^ q) (fun s => UInt32.ofNat (Swar.word cvs[brev q s]! w))
  have hP : ∀ w < 4, P w < 2 ^ S := fun w _ => slots_lt _ _
  have split : planeP S 8 P = planeP S 4 P + 2 ^ (4 * S) * planeP S 4 (fun i => P (4 + i)) := by
    rw [show (8 : Nat) = 4 + 4 from rfl, planeP_append, Nat.mul_comm S 4]
  have hlt : planeP S 4 P < 2 ^ (4 * S) := by rw [Nat.mul_comm]; exact planeP_lt hP
  have ha : Nat.land (planeP S 8 P) (2 ^ (4 * S) - 1) = planeP S 4 P := by
    rw [land_two_pow_sub_one, split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hb : Nat.shiftRight (planeP S 8 P) (4 * S) = planeP S 4 (fun i => P (4 + i)) := by
    rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [ha, hb, planeP_four, planeP_four]
  rfl

/-! ## One parent level -/

theorem shiftRight_eq_div (x n : Nat) : Nat.shiftRight x n = x / 2 ^ n := by
  rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]

/-- Lane `l` of a row of width `2m`: its low and high halves are planes of width `m`. -/
theorem lane_halves (m : Nat) (f : Nat → Nat → UInt32) (l : Nat) (hl : l < 4) :
    Nat.land (Nat.shiftRight (wrow (2 * m) f) (Nat.mul (Nat.mul 64 (2 * m)) l))
        (Nat.sub (2 ^ Nat.mul 64 m) 1) = slots m (f l) ∧
      Nat.land (Nat.shiftRight (wrow (2 * m) f) (Nat.add (Nat.mul (Nat.mul 64 (2 * m)) l) (Nat.mul 64 m)))
        (Nat.sub (2 ^ Nat.mul 64 m) 1) = slots m (fun s => f l (m + s)) := by
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, land_two_pow_sub_one, shiftRight_eq_div]
  set X := 2 ^ (64 * m)
  have hX : 0 < X := Nat.two_pow_pos _
  have hsplit : ∀ g, slots (2 * m) g = slots m g + X * slots m (fun s => g (m + s)) := by
    intro g; unfold slots; rw [Nat.two_mul, planeP_append]
  have hlane : ∀ l', slots (2 * m) (f l') < X * X := by
    intro l'; have := slots_lt (2 * m) (f l'); rwa [show 64 * (2 * m) = 64 * m + 64 * m by ring, Nat.pow_add] at this
  -- `wrow (2m) f / X^(2l) = slots (2m) (f l) + X^2 * rest`
  have hdiv : ∃ R, wrow (2 * m) f / 2 ^ (64 * (2 * m) * l) = slots (2 * m) (f l) + X * X * R := by
    have hXX : 2 ^ (64 * (2 * m)) = X * X := by
      rw [show 64 * (2 * m) = 64 * m + 64 * m by ring, Nat.pow_add]
    have hpow : ∀ t, 2 ^ (64 * (2 * m) * t) = (X * X) ^ t := by
      intro t; rw [Nat.pow_mul, hXX]
    unfold wrow; rw [gather_eq, hXX, hpow]
    have hA := hlane 0
    have hB := hlane 1
    have hXX0 : 0 < X * X := Nat.mul_pos hX hX
    have hC := hlane 2
    interval_cases l
    · exact ⟨slots (2 * m) (f 1) + X * X * (slots (2 * m) (f 2) + X * X * slots (2 * m) (f 3)), by simp⟩
    · refine ⟨slots (2 * m) (f 2) + X * X * slots (2 * m) (f 3), ?_⟩
      rw [pow_one, Nat.add_mul_div_left _ _ hXX0, Nat.div_eq_of_lt hA, Nat.zero_add]
    · refine ⟨slots (2 * m) (f 3), ?_⟩
      generalize slots (2 * m) (f 0) = A at *
      generalize slots (2 * m) (f 1) = B at *
      generalize slots (2 * m) (f 2) = C at *
      generalize slots (2 * m) (f 3) = D at *
      rw [show A + X * X * (B + X * X * (C + X * X * D)) = (A + X * X * B) + (X * X) ^ 2 * (C + X * X * D) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by nlinarith), Nat.zero_add]
    · refine ⟨0, ?_⟩
      generalize slots (2 * m) (f 0) = A at *
      generalize slots (2 * m) (f 1) = B at *
      generalize slots (2 * m) (f 2) = C at *
      generalize slots (2 * m) (f 3) = D at *
      rw [show A + X * X * (B + X * X * (C + X * X * D)) = (A + X * X * (B + X * X * C)) + (X * X) ^ 3 * D by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by
          have : B + X * X * C < (X * X) ^ 2 := by nlinarith
          nlinarith), Nat.zero_add]
      simp
  obtain ⟨R, hR⟩ := hdiv
  rw [hR, hsplit]
  have hs0 : slots m (f l) < X := slots_lt _ _
  have hs1 : slots m (fun s => f l (m + s)) < X := slots_lt _ _
  constructor
  · rw [show slots m (f l) + X * slots m (fun s => f l (m + s)) + X * X * R =
        slots m (f l) + X * (slots m (fun s => f l (m + s)) + X * R) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs0]
  · rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hR, hsplit,
      show slots m (f l) + X * slots m (fun s => f l (m + s)) + X * X * R =
        slots m (f l) + X * (slots m (fun s => f l (m + s)) + X * R) by ring,
      Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt hs0, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs1]

theorem ivB_eq (k : Nat) : (width k).ivB = wrow k (fun l _ => iv[4 + l % 4]'(by omega)) := by
  show gather (Nat.mul 64 k) (Nat.mul (iv32 4) (rep 1 64 k)) (Nat.mul (iv32 5) (rep 1 64 k))
    (Nat.mul (iv32 6) (rep 1 64 k)) (Nat.mul (iv32 7) (rep 1 64 k)) = _
  simp only [ones_eq, wrow, slots]
  rw [iv32_eq 4 (by decide), iv32_eq 5 (by decide), iv32_eq 6 (by decide), iv32_eq 7 (by decide)]
  rfl

theorem slots_zero (k : Nat) : slots k (fun _ => 0) = 0 := by
  unfold slots; induction k with
  | zero => rfl
  | succ k ih => rw [planeP_succ, ih]; simp

theorem parents_eq (m : Nat) (root : Bool) (C : Nat → CV) :
    parents (width m) root (Nat.mul 64 (2 * m)) (cvRowsW (2 * m) C) =
      cvRowsW m (fun s => parentOutput compress32 root (C s) (C (m + s))) := by
  let inp : Nat → Input := fun s => parentInput root (C s) (C (m + s))
  have ha : (width m).ivA = wrow m (fun l j => (inp j).cv[l % 4]'(by omega)) := ivA_eq m
  have hb : (width m).ivB = wrow m (fun l j => (inp j).cv[4 + l % 4]'(by omega)) := ivB_eq m
  have hd : gather (width m).u 0 0 (Nat.mul 64 (width m).ones)
      (Nat.mul (if root then 12 else 4) (width m).ones) = wrow m (fun l j => dLane (inp j) l) := by
    show gather (Nat.mul 64 m) 0 0 (Nat.mul 64 (rep 1 64 m)) (Nat.mul (if root then 12 else 4) (rep 1 64 m)) = _
    rw [ones_eq, ones_eq]
    have z0 : 0 = slots m (fun j => dLane (inp j) 0) :=
      (slots_zero m).symm.trans (slots_congr fun j _ => by simp [dLane, inp, parentInput])
    have z1 : 0 = slots m (fun j => dLane (inp j) 1) :=
      (slots_zero m).symm.trans (slots_congr fun j _ => by simp [dLane, inp, parentInput])
    have z2 : planeP 64 m (fun _ => 64) = slots m (fun j => dLane (inp j) 2) :=
      planeP_congr fun j _ => by simp [dLane, inp, parentInput]
    have z3 : planeP 64 m (fun _ => if root then 12 else 4) = slots m (fun j => dLane (inp j) 3) :=
      planeP_congr fun j _ => by cases root <;> rfl
    trans gather (Nat.mul 64 m) (slots m fun j => dLane (inp j) 0) (slots m fun j => dLane (inp j) 1)
      (slots m fun j => dLane (inp j) 2) (slots m fun j => dLane (inp j) 3)
    · congr 1
    · rfl
  have hm : (⟨Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).a (Nat.mul (Nat.mul 64 (2 * m)) 0)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).a (Nat.mul (Nat.mul 64 (2 * m)) 1)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).a (Nat.mul (Nat.mul 64 (2 * m)) 2)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).a (Nat.mul (Nat.mul 64 (2 * m)) 3)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).b (Nat.mul (Nat.mul 64 (2 * m)) 0)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).b (Nat.mul (Nat.mul 64 (2 * m)) 1)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).b (Nat.mul (Nat.mul 64 (2 * m)) 2)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).b (Nat.mul (Nat.mul 64 (2 * m)) 3)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).a (Nat.add (Nat.mul (Nat.mul 64 (2 * m)) 0) (width m).u)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).a (Nat.add (Nat.mul (Nat.mul 64 (2 * m)) 1) (width m).u)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).a (Nat.add (Nat.mul (Nat.mul 64 (2 * m)) 2) (width m).u)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).a (Nat.add (Nat.mul (Nat.mul 64 (2 * m)) 3) (width m).u)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).b (Nat.add (Nat.mul (Nat.mul 64 (2 * m)) 0) (width m).u)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).b (Nat.add (Nat.mul (Nat.mul 64 (2 * m)) 1) (width m).u)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).b (Nat.add (Nat.mul (Nat.mul 64 (2 * m)) 2) (width m).u)) (Nat.sub (2 ^ (width m).u) 1),
      Nat.land (Nat.shiftRight (cvRowsW (2 * m) C).b (Nat.add (Nat.mul (Nat.mul 64 (2 * m)) 3) (width m).u)) (Nat.sub (2 ^ (width m).u) 1)⟩
      : Msg) = msgW m (fun j => (inp j).block) := by
    simp only [cvRowsW]
    have hu : (width m).u = Nat.mul 64 m := rfl
    rw [hu]
    simp only [(lane_halves m _ 0 (by decide)).1, (lane_halves m _ 1 (by decide)).1,
      (lane_halves m _ 2 (by decide)).1, (lane_halves m _ 3 (by decide)).1,
      (lane_halves m _ 0 (by decide)).2, (lane_halves m _ 1 (by decide)).2,
      (lane_halves m _ 2 (by decide)).2, (lane_halves m _ 3 (by decide)).2]
    simp only [msgW, inp, parentInput]
    congr 1 <;> refine slots_congr fun j _ => ?_ <;>
      first | (rw [Vector.getElem_append_right] <;> first | rfl | omega) | rw [Vector.getElem_append_left]
  simp only [parents]
  rw [hm, ha, hb, hd, stepW_eq]
  rfl

/-! ## The perfect tree -/

/-- Node `i` of level `ℓ`. -/
def node (C : Nat → CV) (ℓ i : Nat) : CV := perfect C ℓ (i * 2 ^ ℓ)

theorem node_succ (C : Nat → CV) (ℓ i : Nat) :
    parentOutput compress32 false (node C ℓ (2 * i)) (node C ℓ (2 * i + 1)) = node C (ℓ + 1) i := by
  simp only [node, perfect]
  congr 2 <;> [ring_nf; ring_nf]

theorem level_eq (C : Nat → CV) (root : Bool) (p ℓ : Nat) :
    parents (width (2 ^ p)) root (Nat.mul 64 (2 ^ (p + 1)))
        (cvRowsW (2 ^ (p + 1)) (fun s => node C ℓ (brev (p + 1) s))) =
      cvRowsW (2 ^ p) (fun s => parentOutput compress32 root (node C ℓ (2 * brev p s))
        (node C ℓ (2 * brev p s + 1))) := by
  rw [show 2 ^ (p + 1) = 2 * 2 ^ p from Nat.pow_succ' .., parents_eq]
  apply cvRowsW_congr
  intro s hs
  rw [brev_succ_lo hs, show 2 ^ p + s = s + 2 ^ p by ring, brev_succ_hi hs]

theorem shiftRight_pow (p : Nat) : Nat.shiftRight (2 ^ (p + 1)) 1 = 2 ^ p := by
  rw [shiftRight_eq_div, Nat.pow_succ, pow_one, Nat.mul_div_cancel _ (by decide)]

/-- The parent levels of `reduce`, with the width argument explicit. -/
def levels (root : Bool) (p w : Nat) (r : Rows) : Rows :=
  Nat.rec (motive := fun _ => Nat → Rows → Rows) (fun _ r => r)
    (fun i ih w r => ih (Nat.shiftRight w 1)
      (parents (width (Nat.shiftRight w 1)) (root && i == 0) (Nat.mul 64 w) r)) p w r

theorem levels_false (C : Nat → CV) : ∀ p ℓ,
    levels false p (2 ^ p) (cvRowsW (2 ^ p) (fun s => node C ℓ (brev p s))) =
      cvRowsW 1 (fun _ => node C (ℓ + p) 0) := by
  intro p
  induction p with
  | zero => intro ℓ; rfl
  | succ p ih =>
    intro ℓ
    show levels false p (Nat.shiftRight (2 ^ (p + 1)) 1)
      (parents (width (Nat.shiftRight (2 ^ (p + 1)) 1)) (false && p == 0) (Nat.mul 64 (2 ^ (p + 1)))
        (cvRowsW (2 ^ (p + 1)) (fun s => node C ℓ (brev (p + 1) s)))) = _
    rw [shiftRight_pow, Bool.false_and, level_eq]
    simp only [node_succ]
    rw [ih (ℓ + 1), show ℓ + 1 + p = ℓ + (p + 1) by ring]

theorem levels_true (C : Nat → CV) : ∀ p ℓ,
    levels true (p + 1) (2 ^ (p + 1)) (cvRowsW (2 ^ (p + 1)) (fun s => node C ℓ (brev (p + 1) s))) =
      cvRowsW 1 (fun _ => parentOutput compress32 true (node C (ℓ + p) 0) (node C (ℓ + p) 1)) := by
  intro p
  induction p with
  | zero =>
    intro ℓ
    show parents (width (Nat.shiftRight (2 ^ 1) 1)) (true && 0 == 0) (Nat.mul 64 (2 ^ (0 + 1)))
      (cvRowsW (2 ^ (0 + 1)) (fun s => node C ℓ (brev (0 + 1) s))) = _
    rw [shiftRight_pow 0]
    rw [level_eq]
    apply cvRowsW_congr
    intro s hs
    have : s = 0 := by simpa using hs
    subst this; rfl
  | succ p ih =>
    intro ℓ
    show levels true (p + 1) (Nat.shiftRight (2 ^ (p + 1 + 1)) 1)
      (parents (width (Nat.shiftRight (2 ^ (p + 1 + 1)) 1)) (true && p + 1 == 0) (Nat.mul 64 (2 ^ (p + 1 + 1)))
        (cvRowsW (2 ^ (p + 1 + 1)) (fun s => node C ℓ (brev (p + 1 + 1) s)))) = _
    rw [shiftRight_pow, show (true && p + 1 == 0) = false from rfl, level_eq]
    simp only [node_succ]
    rw [ih (ℓ + 1), show ℓ + 1 + p = ℓ + (p + 1) by ring]

/-! ## Packing the result -/

theorem wrow_one (f : Nat → Nat → UInt32) :
    wrow 1 f = Swar.rowU (f 0 0) (f 1 0) (f 2 0) (f 3 0) := by
  simp only [wrow, slots, planeP_succ, planeP_zero, gather_eq, Swar.rowU, Swar.rowN]; ring

theorem pack_cvRowsW (X : CV) :
    pack (cvRowsW 1 (fun _ => X)).a (cvRowsW 1 (fun _ => X)).b = (CV.toO256 X).toNat := by
  simp only [cvRowsW, wrow_one, pack, (Swar.lane_rowU _ _ _ _).1, (Swar.lane_rowU _ _ _ _).2.1,
    (Swar.lane_rowU _ _ _ _).2.2.1, (Swar.lane_rowU _ _ _ _).2.2.2]
  exact Swar.pack8_toO256 X

/-! ## The tree -/

theorem cvRows_node (q : Nat) (cvs : List Nat) (hlen : cvs.length = 2 ^ q) :
    cvRows q cvs = cvRowsW (2 ^ q) (fun s => node (fun j => Swar.cvOfNat cvs[j]!) 0 (brev q s)) := by
  rw [cvRows_eq q cvs hlen]
  apply cvRowsW_congr; intro s _
  simp [node, perfect]

/-- `2^q` chaining values to their subtree chaining value. -/
theorem cvTree_eq (q : Nat) (cvs : List Nat) (hlen : cvs.length = 2 ^ q) :
    cvTree false q cvs = (CV.toO256 (perfect (fun j => Swar.cvOfNat cvs[j]!) q 0)).toNat := by
  unfold cvTree reduce
  rw [cvRows_node q cvs hlen]
  have := levels_false (fun j => Swar.cvOfNat cvs[j]!) q 0
  simp only [levels] at this
  rw [this, pack_cvRowsW]
  simp [node]

/-- `2^(q+1)` chaining values to the root output. -/
theorem cvTree_root_eq (q : Nat) (cvs : List Nat) (hlen : cvs.length = 2 ^ (q + 1)) :
    cvTree true (q + 1) cvs =
      (CV.toO256 (parentOutput compress32 true (perfect (fun j => Swar.cvOfNat cvs[j]!) q 0)
        (perfect (fun j => Swar.cvOfNat cvs[j]!) q (2 ^ q)))).toNat := by
  unfold cvTree reduce
  rw [cvRows_node (q + 1) cvs hlen]
  have := levels_true (fun j => Swar.cvOfNat cvs[j]!) q 0
  simp only [levels] at this
  rw [this, pack_cvRowsW]
  simp [node]

/-! ## On packed numbers: the `Swar.parentNat` tree -/

theorem cvOfNat_eq {x : Nat} (hx : x < 2 ^ 256) : Swar.cvOfNat x = O256.toCV (BitVec.ofNat 256 x) := by
  have h : (BitVec.ofNat 256 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  conv_lhs => rw [← h, ← CV.toO256_toCV (BitVec.ofNat 256 x)]
  exact Swar.cvOfNat_toO256 _

theorem toNat_cvOfNat {x : Nat} (hx : x < 2 ^ 256) : (CV.toO256 (Swar.cvOfNat x)).toNat = x := by
  rw [cvOfNat_eq hx, CV.toO256_toCV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem perfectNat_eq (c : Nat → Nat) (hc : ∀ j, c j < 2 ^ 256) : ∀ ℓ off,
    perfectNat c ℓ off = (CV.toO256 (perfect (fun j => Swar.cvOfNat (c j)) ℓ off)).toNat := by
  intro ℓ
  induction ℓ with
  | zero => intro off; exact (toNat_cvOfNat (hc off)).symm
  | succ ℓ ih =>
    intro off
    rw [perfectNat, ih, ih, Swar.parentNat_eq, O256.toCV_toO256, O256.toCV_toO256]
    rfl

theorem getElem!_lt {cvs : List Nat} (hlt : ∀ x ∈ cvs, x < 2 ^ 256) (j : Nat) : cvs[j]! < 2 ^ 256 := by
  by_cases h : j < cvs.length
  · rw [getElem!_pos cvs j h]; exact hlt _ (List.getElem_mem h)
  · rw [getElem!_neg cvs j h]; exact Nat.two_pow_pos _

theorem cvTree_eq_perfectNat (q : Nat) (cvs : List Nat) (hlen : cvs.length = 2 ^ q)
    (hlt : ∀ x ∈ cvs, x < 2 ^ 256) : cvTree false q cvs = perfectNat (fun j => cvs[j]!) q 0 := by
  rw [cvTree_eq q cvs hlen, perfectNat_eq _ (getElem!_lt hlt)]

theorem cvTree_root_eq_parentNat (q : Nat) (cvs : List Nat) (hlen : cvs.length = 2 ^ (q + 1))
    (hlt : ∀ x ∈ cvs, x < 2 ^ 256) :
    cvTree true (q + 1) cvs =
      Swar.parentNat true (perfectNat (fun j => cvs[j]!) q 0) (perfectNat (fun j => cvs[j]!) q (2 ^ q)) := by
  rw [cvTree_root_eq q cvs hlen, perfectNat_eq _ (getElem!_lt hlt), perfectNat_eq _ (getElem!_lt hlt),
    Swar.parentNat_eq, O256.toCV_toO256, O256.toCV_toO256]

end Silmaril.Proofs.Crypto.Blake3.Wide
