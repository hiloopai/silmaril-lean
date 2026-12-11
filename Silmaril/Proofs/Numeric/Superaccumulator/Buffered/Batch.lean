module

public import Silmaril.Numeric.Superaccumulator.Buffered.Defs

/-! # Metadata cancellation and exact extraction from a wrapped batch -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Buffered

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Superaccumulator
open Silmaril.Numeric.Superaccumulator.Buffered

variable {i f : ℕ} {b : Batch}

theorem key_lt (x : Binary64) : key x < 4096 := by
  have := (raw x).isLt
  unfold key
  omega

theorem fields_eq (x : Binary64) :
    x.fields = ⟨negative (key x), exponent (key x), (raw x).toNat % 2 ^ 52⟩ := by
  unfold negative key
  rw [Nat.testBit_div_two_pow]
  rfl

theorem raw_eq (x : Binary64) :
    raw x = BitVec.ofNat 64 (key x * 2 ^ 52 + x.fields.frac) := by
  rw [fields_eq, key, Nat.div_add_mod', BitVec.ofNat_toNat]
  rfl

theorem scalarTerm_eq (x : Binary64) :
    scalarTerm x = if exponent (key x) = 2047 then 0
      else align (key x) (x.fields.frac + leading (key x)) := by
  simp only [scalarTerm, significand, shift, fields_eq, align, keyShift, leading,
    show Std.Interchange.binary64.expMax = 2047 from rfl,
    show Std.Interchange.binary64.t = 52 from rfl]
  split
  · simp
  · by_cases hz : exponent (key x) = 0 <;> simp [hz, Nat.add_comm]

theorem rep_empty (i : ℕ) : ({} : Batch).Rep i 0 := by
  simp [Batch.Rep]

theorem rep_push (h : b.Rep i f) (hc : b.used < limit) (x : Binary64) (hk : key x = i) :
    (b.push x).Rep i (f + x.fields.frac) := by
  have hf : x.fields.frac < 2 ^ 52 := Nat.mod_lt _ (by decide)
  obtain ⟨_, hb, hw⟩ := h
  simp only [Batch.Rep, Batch.push]
  refine ⟨by omega, by omega, ?_⟩
  rw [hw, raw_eq, hk, ← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul]
  congr 1
  omega

theorem fractions_eq (h : b.Rep i f) : b.fractions i = f := by
  obtain ⟨hc, hf, hw⟩ := h
  have he : b.used * (i * 2 ^ 52) + f + (limit - b.used) * (i * 2 ^ 52) =
      i * 2 ^ 64 + f := by
    rw [Nat.add_right_comm, ← Nat.add_mul, Nat.add_sub_of_le hc]
    unfold limit
    omega
  have hlt : f < 2 ^ 64 := by unfold limit at hc; omega
  rw [Batch.fractions, hw, ← BitVec.ofNat_add, he, BitVec.toNat_ofNat]
  simpa using hlt

theorem coefficient_le (h : b.Rep i f) :
    b.coefficient i ≤ b.used * (2 ^ 52 - 1 + leading i) := by
  rw [Batch.coefficient, fractions_eq h, Nat.mul_add]
  exact Nat.add_le_add_right h.2.1 _

theorem coefficient_lt (h : b.Rep i f) :
    b.coefficient i < if exponent i = 0 then 2 ^ 64 else 2 ^ 65 := by
  have hb := coefficient_le h
  have hc := h.1
  unfold limit at hc
  unfold leading at hb
  split <;> simp_all only [↓reduceIte] <;> omega

theorem limbs_spec (h : b.Rep i f) {offset : ℕ} (ho : offset < 32) :
    let t := b.limbs i offset
    t.lo < 2 ^ 32 ∧ t.mid < 2 ^ 32 ∧ t.hi < 2 ^ 32 ∧
      t.lo + t.mid * 2 ^ 32 + t.hi * 2 ^ 64 = b.coefficient i * 2 ^ offset := by
  have hc := coefficient_lt h
  have hb : b.coefficient i < 2 ^ 65 := by split at hc <;> omega
  have hp : (2 : ℕ) ^ offset ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hv := (Nat.mul_le_mul_left (b.coefficient i) hp).trans_lt
    (Nat.mul_lt_mul_of_pos_right hb (by decide : 0 < 2 ^ 31))
  simp only [Batch.limbs]
  omega

theorem limbs_place (h : b.Rep i f) (s : ℕ) :
    let t := b.limbs i (s % 32)
    (t.lo + t.mid * 2 ^ 32 + t.hi * 2 ^ 64) * 2 ^ (32 * (s / 32)) =
      b.coefficient i * 2 ^ s := by
  have ht := limbs_spec h (Nat.mod_lt s (by decide : 0 < 32))
  dsimp only
  rw [ht.2.2.2, Nat.mul_assoc, ← pow_add, Nat.mod_add_div]

theorem grid_empty (i : ℕ) : ({} : Batch).grid i = 0 := by
  rw [Batch.grid, Batch.coefficient, fractions_eq (rep_empty i)]
  simp [align]

theorem grid_push (h : b.Rep i f) (hc : b.used < limit) (x : Binary64)
    (hk : key x = i) (he : exponent i ≠ 2047) :
    (b.push x).grid i = b.grid i + scalarTerm x := by
  rw [scalarTerm_eq, hk, ite_eq_right he, Batch.grid, Batch.grid, Batch.coefficient,
    Batch.coefficient, fractions_eq (rep_push h hc x hk), fractions_eq h]
  have hadd : f + x.fields.frac + (b.push x).used * leading i =
      (f + b.used * leading i) + (x.fields.frac + leading i) := by
    simp only [Batch.push, Nat.add_mul, Nat.one_mul]
    omega
  rw [hadd]
  unfold align
  split <;> simp only [Nat.cast_add, neg_add, add_mul]

theorem batch_spec (xs : List Binary64) (hk : ∀ x ∈ xs, key x = i)
    (hc : xs.length ≤ limit) :
    let v := xs.foldl Batch.push {}
    v.used = xs.length ∧ v.Rep i (xs.map (fun x => x.fields.frac)).sum := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨rfl, rep_empty i⟩
  | append_singleton xs x ih =>
    simp only [List.length_append, List.length_singleton] at hc
    obtain ⟨hn, hv⟩ := ih (fun y hy => hk y (by simp [hy])) (by omega)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_singleton]
    exact ⟨by simp only [Batch.push, hn], rep_push hv (by omega) x (hk x (by simp))⟩

theorem batch_grid (xs : List Binary64) (hk : ∀ x ∈ xs, key x = i)
    (hc : xs.length ≤ limit) (he : exponent i ≠ 2047) :
    (xs.foldl Batch.push {}).grid i = (xs.map scalarTerm).sum := by
  induction xs using List.reverseRecOn with
  | nil => exact grid_empty i
  | append_singleton xs x ih =>
    simp only [List.length_append, List.length_singleton] at hc
    have hk' : ∀ y ∈ xs, key y = i := fun y hy => hk y (by simp [hy])
    obtain ⟨hn, hv⟩ := batch_spec xs hk' (by omega)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_singleton]
    rw [grid_push hv (by omega) x (hk x (by simp)) he, ih hk' (by omega)]

theorem next_spec (h : b.Rep i f) (x : Binary64) (hk : key x = i) (he : exponent i ≠ 2047) :
    let p := b.next i x
    (0 < p.1.used ∧ ∃ g, p.1.Rep i g) ∧ p.2 + p.1.grid i = b.grid i + scalarTerm x := by
  unfold Batch.next
  split
  · have hc : ({} : Batch).used < limit := by decide
    refine ⟨⟨by simp [Batch.push], _, rep_push (rep_empty i) hc x hk⟩, ?_⟩
    rw [grid_push (rep_empty i) hc x hk he, grid_empty, zero_add]
  · have hc : b.used < limit := by have := h.1; omega
    refine ⟨⟨by simp [Batch.push], _, rep_push h hc x hk⟩, ?_⟩
    rw [grid_push h hc x hk he, zero_add]

end Silmaril.Proofs.Numeric.Superaccumulator.Buffered
