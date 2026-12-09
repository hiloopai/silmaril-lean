module

public import Silmaril.Proofs.Crypto.Blake3.Wide.Planes
public import Silmaril.Proofs.Crypto.Blake3.Swar.Lanes
import Mathlib.Tactic

/-! # Lane operations on wide rows

`slots n f` holds `n` `UInt32` values in 64-bit slots. A row of width `k` is
`wrow k f = gather (64 k) (slots k (f 0)) … (slots k (f 3))`: lane `l` of instance `j` is
`f l j`. Each lane operation of `Silmaril.Crypto.Blake3.Wide` maps rows of `UInt32` lanes to the
row of the `UInt32` operation, with no side conditions; `lrot` permutes the lanes.
-/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Wide

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Wide

/-- The `4 k` slots of a row, in order. -/
def flat (k : Nat) (f : Nat → Nat → UInt32) (s : Nat) : UInt32 :=
  if s < k then f 0 s else if s < 2 * k then f 1 (s - k) else if s < 3 * k then f 2 (s - 2 * k)
  else f 3 (s - 3 * k)

theorem slots_congr {n : Nat} {f g : Nat → UInt32} (h : ∀ i < n, f i = g i) :
    slots n f = slots n g :=
  planeP_congr fun i hi => by rw [h i hi]

theorem lt64 (x : UInt32) : x.toNat < 2 ^ 64 := Nat.lt_trans x.toNat_lt (by decide)

theorem slots_lt (n : Nat) (f : Nat → UInt32) : slots n f < 2 ^ (64 * n) :=
  planeP_lt fun i _ => lt64 (f i)

theorem gather_eq (u a b c d : Nat) :
    gather u a b c d = a + 2 ^ u * (b + 2 ^ u * (c + 2 ^ u * d)) := by
  simp only [gather, Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]; ring

theorem wrow_congr {k : Nat} {f g : Nat → Nat → UInt32}
    (h0 : ∀ j < k, f 0 j = g 0 j) (h1 : ∀ j < k, f 1 j = g 1 j) (h2 : ∀ j < k, f 2 j = g 2 j)
    (h3 : ∀ j < k, f 3 j = g 3 j) : wrow k f = wrow k g := by
  unfold wrow; rw [slots_congr h0, slots_congr h1, slots_congr h2, slots_congr h3]

theorem wrow_flat (k : Nat) (f : Nat → Nat → UInt32) : wrow k f = slots (4 * k) (flat k f) := by
  have h0 : slots k (f 0) = planeP 64 k (fun i => (flat k f i).toNat) :=
    planeP_congr fun i hi => by simp [flat, hi]
  have h1 : slots k (f 1) = planeP 64 k (fun i => (flat k f (k + i)).toNat) :=
    planeP_congr fun i hi => by
      simp [flat, show ¬ k + i < k by omega, show k + i < 2 * k by omega]
  have h2 : slots k (f 2) = planeP 64 k (fun i => (flat k f (k + (k + i))).toNat) :=
    planeP_congr fun i hi => by
      simp [flat, show ¬ k + (k + i) < k by omega, show ¬ k + (k + i) < 2 * k by omega,
        show k + (k + i) < 3 * k by omega, show k + (k + i) - 2 * k = i by omega]
  have h3 : slots k (f 3) = planeP 64 k (fun i => (flat k f (k + (k + (k + i)))).toNat) :=
    planeP_congr fun i hi => by
      simp [flat, show ¬ k + (k + (k + i)) < k by omega, show ¬ k + (k + (k + i)) < 2 * k by omega,
        show ¬ k + (k + (k + i)) < 3 * k by omega, show k + (k + (k + i)) - 3 * k = i by omega]
  rw [wrow, gather_eq, h0, h1, h2, h3, show 4 * k = k + (k + (k + k)) by omega]
  unfold slots
  rw [planeP_append, planeP_append, planeP_append]

/-! ## Slot-wise operations on planes of 64-bit slots -/

/-- The lane mask: the low 32 bits of every slot. -/
theorem laneMask_planeP (n : Nat) : rep 0xFFFFFFFF 64 n = planeP 64 n (fun _ => 2 ^ 32 - 1) :=
  rep_eq (by decide) _ _

theorem land_mask {n : Nat} {F : Nat → Nat} (hF : ∀ i < n, F i < 2 ^ 64) :
    Nat.land (planeP 64 n F) (planeP 64 n (fun _ => 2 ^ 32 - 1)) =
      planeP 64 n (fun i => F i % 2 ^ 32) := by
  apply Nat.eq_of_testBit_eq; intro b
  show (planeP 64 n F &&& _).testBit b = _
  rw [Nat.testBit_and, testBit_planeP (by decide) hF, testBit_planeP (by decide) (fun _ _ => by decide),
    testBit_planeP (by decide) (fun i hi => Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  simp only [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases h : b < 64 * n <;> simp [h, Bool.and_comm]

theorem xor_planeP {n : Nat} {F G : Nat → Nat} (hF : ∀ i < n, F i < 2 ^ 64)
    (hG : ∀ i < n, G i < 2 ^ 64) :
    Nat.xor (planeP 64 n F) (planeP 64 n G) = planeP 64 n (fun i => F i ^^^ G i) := by
  apply Nat.eq_of_testBit_eq; intro b
  show (planeP 64 n F ^^^ planeP 64 n G).testBit b = _
  rw [Nat.testBit_xor, testBit_planeP (by decide) hF, testBit_planeP (by decide) hG,
    testBit_planeP (by decide) (fun i hi => Nat.xor_lt_two_pow (hF i hi) (hG i hi))]
  by_cases h : b < 64 * n <;> simp [h, Nat.testBit_xor]

theorem shiftRight_land_mask {n r : Nat} {F : Nat → Nat} (hF : ∀ i < n, F i < 2 ^ 64)
    (hr : r ≤ 32) :
    Nat.land (Nat.shiftRight (planeP 64 n F) r) (planeP 64 n (fun _ => 2 ^ 32 - 1)) =
      planeP 64 n (fun i => F i >>> r % 2 ^ 32) := by
  apply Nat.eq_of_testBit_eq; intro b
  show (planeP 64 n F >>> r &&& _).testBit b = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_planeP (by decide) hF,
    testBit_planeP (by decide) (fun _ _ => by decide),
    testBit_planeP (by decide) (fun i hi => Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  simp only [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : b < 64 * n
  · by_cases h2 : b % 64 < 32
    · simp [h, h2, show r + b < 64 * n by omega, show (r + b) / 64 = b / 64 by omega,
        show (r + b) % 64 = r + b % 64 by omega]
    · simp [h2]
  · simp [h]

/-! ## Rows -/

theorem toNat_flat (k : Nat) (f : Nat → Nat → UInt32) (s : Nat) :
    (flat k f s).toNat = (if s < k then (f 0 s).toNat else if s < 2 * k then (f 1 (s - k)).toNat
      else if s < 3 * k then (f 2 (s - 2 * k)).toNat else (f 3 (s - 3 * k)).toNat) := by
  unfold flat; split_ifs <;> rfl

/-- Pointwise maps commute with `flat`. -/
theorem flat_map2 (k : Nat) (op : UInt32 → UInt32 → UInt32) (f g : Nat → Nat → UInt32) (s : Nat) :
    op (flat k f s) (flat k g s) = flat k (fun l j => op (f l j) (g l j)) s := by
  unfold flat; split_ifs <;> rfl

theorem flat_map3 (k : Nat) (op : UInt32 → UInt32 → UInt32 → UInt32) (f g h : Nat → Nat → UInt32)
    (s : Nat) : op (flat k f s) (flat k g s) (flat k h s) = flat k (fun l j => op (f l j) (g l j) (h l j)) s := by
  unfold flat; split_ifs <;> rfl

theorem flat_map1 (k : Nat) (op : UInt32 → UInt32) (f : Nat → Nat → UInt32) (s : Nat) :
    op (flat k f s) = flat k (fun l j => op (f l j)) s := by
  unfold flat; split_ifs <;> rfl

theorem L_eq (k : Nat) : (width k).L = planeP 64 (4 * k) (fun _ => 2 ^ 32 - 1) := by
  show rep 0xFFFFFFFF 64 (Nat.mul 4 k) = _
  rw [laneMask_planeP]; rfl

theorem xor_wrow (k : Nat) (f g : Nat → Nat → UInt32) :
    Nat.xor (wrow k f) (wrow k g) = wrow k (fun l j => f l j ^^^ g l j) := by
  rw [wrow_flat, wrow_flat, wrow_flat]
  unfold slots
  rw [xor_planeP (fun i _ => lt64 _) (fun i _ => lt64 _)]
  exact planeP_congr fun i _ => by rw [← UInt32.toNat_xor, flat_map2 k (· ^^^ ·)]

theorem add2_wrow (k : Nat) (f g : Nat → Nat → UInt32) :
    Nat.land (Nat.add (wrow k f) (wrow k g)) (width k).L = wrow k (fun l j => f l j + g l j) := by
  rw [wrow_flat, wrow_flat, wrow_flat, L_eq]
  unfold slots
  rw [Nat.add_eq, planeP_add, land_mask (fun i _ => by
    have h1 := (flat k f i).toNat_lt; have h2 := (flat k g i).toNat_lt; omega)]
  exact planeP_congr fun i _ => by rw [← UInt32.toNat_add, flat_map2 k (· + ·)]

theorem add3_wrow (k : Nat) (f g h : Nat → Nat → UInt32) :
    Nat.land (Nat.add (Nat.add (wrow k f) (wrow k g)) (wrow k h)) (width k).L =
      wrow k (fun l j => f l j + g l j + h l j) := by
  rw [wrow_flat, wrow_flat, wrow_flat, wrow_flat, L_eq]
  unfold slots
  rw [Nat.add_eq, Nat.add_eq, planeP_add, planeP_add, land_mask (fun i _ => by
    have h1 := (flat k f i).toNat_lt; have h2 := (flat k g i).toNat_lt
    have h3 := (flat k h i).toNat_lt; omega)]
  refine planeP_congr fun i _ => ?_
  rw [← flat_map3 k (fun a b c => a + b + c), UInt32.toNat_add, UInt32.toNat_add]
  rw [Nat.mod_add_mod]

theorem rotr_wrow (k : Nat) (f : Nat → Nat → UInt32) {n : Nat} (hn : n < 32) :
    Nat.land (Nat.shiftRight (Nat.mul (wrow k f) 4294967297) n) (width k).L =
      wrow k (fun l j => Word.rotateRight (f l j) ⟨n, hn⟩) := by
  rw [wrow_flat, wrow_flat, L_eq]
  unfold slots
  rw [Nat.mul_eq, planeP_mul, shiftRight_land_mask (fun i _ => by
    have h1 := (flat k f i).toNat_lt; omega) (by omega)]
  refine planeP_congr fun i _ => ?_
  rw [← flat_map1 k (fun x => Word.rotateRight x ⟨n, hn⟩), ← Swar.rotr_lane _ hn,
    Nat.shiftLeft_eq]
  congr 2; ring

/-! ## Lane rotation -/

theorem R_eq (k : Nat) : (width k).R = (2 ^ (64 * k)) ^ 4 + 1 := by
  show 2 ^ Nat.mul 256 k + 1 = _
  rw [← Nat.pow_mul]; congr 2; show 256 * k = 64 * k * 4; ring

theorem W_eq (k : Nat) : (width k).W = (2 ^ (64 * k)) ^ 4 - 1 := by
  show 2 ^ Nat.mul 256 k - 1 = _
  rw [← Nat.pow_mul]; congr 2; show 256 * k = 64 * k * 4; ring

private theorem rot_div_mod {lo X Y Z t : Nat} (hX : 0 < X) (hlo : lo < X ^ t) (hY : Y < X ^ 4) :
    (lo + X ^ t * (Y + X ^ 4 * Z)) / X ^ t % X ^ 4 = Y := by
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hX), Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hY]

theorem lrot_gather {X A B C D : Nat} (hX : 0 < X) (hA : A < X) (hB : B < X) (hC : C < X)
    (hD : D < X) (u : Nat) (hu : X = 2 ^ u) :
    lrot (X ^ 4 + 1) (X ^ 4 - 1) (gather u A B C D) u = gather u B C D A ∧
      lrot (X ^ 4 + 1) (X ^ 4 - 1) (gather u A B C D) (Nat.mul 2 u) = gather u C D A B ∧
      lrot (X ^ 4 + 1) (X ^ 4 - 1) (gather u A B C D) (Nat.mul 3 u) = gather u D A B C := by
  have row_lt : ∀ {a b c d : Nat}, a < X → b < X → c < X → d < X →
      a + X * (b + X * (c + X * d)) < X ^ 4 := by
    intro a b c d ha hb hc hd
    have h1 : c + X * d < X ^ 2 := by nlinarith
    have h2 : b + X * (c + X * d) < X ^ 3 := by nlinarith
    nlinarith
  have s1 : ∀ x, Nat.shiftRight x u = x / X ^ 1 := by
    intro x; rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, hu, pow_one]
  have s2 : ∀ x, Nat.shiftRight x (2 * u) = x / X ^ 2 := by
    intro x; rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, hu, ← Nat.pow_mul, Nat.mul_comm]
  have s3 : ∀ x, Nat.shiftRight x (3 * u) = x / X ^ 3 := by
    intro x; rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, hu, ← Nat.pow_mul, Nat.mul_comm]
  have m4 : ∀ x, Nat.land x (X ^ 4 - 1) = x % X ^ 4 := by
    intro x; rw [hu, ← Nat.pow_mul, land_two_pow_sub_one]
  simp only [lrot, gather_eq, ← hu, Nat.mul_eq, s1, s2, s3, m4]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (A + X * (B + X * (C + X * D))) * (X ^ 4 + 1) =
        A + X ^ 1 * ((B + X * (C + X * (D + X * A))) + X ^ 4 * (B + X * (C + X * D))) by ring]
    exact rot_div_mod hX (by simpa using hA) (row_lt hB hC hD hA)
  · rw [show (A + X * (B + X * (C + X * D))) * (X ^ 4 + 1) =
        (A + X * B) + X ^ 2 * ((C + X * (D + X * (A + X * B))) + X ^ 4 * (C + X * D)) by ring]
    exact rot_div_mod (t := 2) hX (by nlinarith) (row_lt hC hD hA hB)
  · rw [show (A + X * (B + X * (C + X * D))) * (X ^ 4 + 1) =
        (A + X * (B + X * C)) + X ^ 3 * ((D + X * (A + X * (B + X * C))) + X ^ 4 * D) by ring]
    have : B + X * C < X ^ 2 := by nlinarith
    exact rot_div_mod (t := 3) hX (by nlinarith) (row_lt hD hA hB hC)

theorem lrot_wrow (k : Nat) (f : Nat → Nat → UInt32) :
    lrot (width k).R (width k).W (wrow k f) (width k).u = wrow k (fun l => f ((l + 1) % 4)) ∧
      lrot (width k).R (width k).W (wrow k f) (width k).u2 = wrow k (fun l => f ((l + 2) % 4)) ∧
      lrot (width k).R (width k).W (wrow k f) (width k).u3 = wrow k (fun l => f ((l + 3) % 4)) := by
  rw [R_eq, W_eq]
  have hu : (width k).u = 64 * k := rfl
  have hu2 : (width k).u2 = Nat.mul 2 (64 * k) := rfl
  have hu3 : (width k).u3 = Nat.mul 3 (64 * k) := rfl
  rw [hu, hu2, hu3]
  exact lrot_gather (Nat.two_pow_pos _) (slots_lt _ _) (slots_lt _ _) (slots_lt _ _) (slots_lt _ _)
    (64 * k) rfl

end Silmaril.Proofs.Crypto.Blake3.Wide
