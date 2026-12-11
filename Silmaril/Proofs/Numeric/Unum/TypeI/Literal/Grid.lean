module

public import Silmaril.Numeric.Unum.TypeI.Literal.Defs
import Silmaril.Numeric.Unum.TypeI.Thms
import Silmaril.Numeric.Exact.Thms

/-! Order and bracketing for the maximum-width magnitude index. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeI.Literal

open Silmaril.Numeric.Unum.TypeI Word

theorem coord_zero (E : Env) : E.coord 0 = 0 := by
  simp [Env.coord, magnitude, coefficient]

theorem coord_next (E : Env) (i : ℕ) :
    E.coord (i + 1) =
      (magnitude (2 ^ E.es) (2 ^ E.fs) (i / 2 ^ (2 ^ E.fs)) (i % 2 ^ (2 ^ E.fs) + 1)).toRat := by
  let b := 2 ^ (2 ^ E.fs)
  have hb : 0 < b := Nat.two_pow_pos _
  have hm := Nat.mod_lt i hb
  have hd := Nat.mod_add_div i b
  change (magnitude _ _ ((i + 1) / b) ((i + 1) % b)).toRat =
    (magnitude _ _ (i / b) (i % b + 1)).toRat
  by_cases h : i % b + 1 = b
  · have hs : (i + 1) / b = i / b + 1 ∧ (i + 1) % b = 0 :=
      (Nat.div_mod_unique hb).mpr ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, hb⟩
    rw [hs.1, hs.2, h, show b = 2 ^ (2 ^ E.fs) from rfl, carry]
  · have hs : (i + 1) / b = i / b ∧ (i + 1) % b = i % b + 1 :=
      (Nat.div_mod_unique hb).mpr ⟨by omega, by omega⟩
    rw [hs.1, hs.2]

theorem coord_strictMono (E : Env) : StrictMono E.coord := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [coord_next]
  simp only [Env.coord, magnitude, Silmaril.Numeric.Exact.Dyadic.toRat_ofScaled,
    Int.cast_natCast]
  apply mul_lt_mul_of_pos_right _ (zpow_pos (by decide) _)
  rw [Nat.cast_lt]
  unfold coefficient
  split <;> omega

private theorem base_ge_two (n : ℕ) : 2 ≤ 2 ^ (2 ^ n) :=
  Nat.pow_le_pow_right (n := 2) (by decide) (Nat.two_pow_pos _)

theorem last_fields (E : Env) :
    E.last / 2 ^ (2 ^ E.fs) = 2 ^ (2 ^ E.es) - 1 ∧
    E.last % 2 ^ (2 ^ E.fs) = 2 ^ (2 ^ E.fs) - 2 := by
  refine (Nat.div_mod_unique (Nat.two_pow_pos _)).mpr ⟨?_, ?_⟩
  · simp [Env.last, Nat.add_comm, Nat.mul_comm]
  · have := base_ge_two E.fs
    omega

theorem lower_spec (E : Env) {a : ℚ} (ha : 0 ≤ a) :
    E.lower a ≤ E.last ∧ E.coord (E.lower a) ≤ a ∧
      (E.lower a < E.last → a < E.coord (E.lower a + 1)) := by
  unfold Env.lower
  split
  · exact ⟨le_rfl, ‹_›, fun h => (lt_irrefl _ h).elim⟩
  · rename_i h
    have hlast : 0 < E.last := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, coord_zero] at h
      exact h ha
    obtain ⟨_, hi, hl, hu⟩ := Silmaril.Numeric.Ieee754.Bisection.lastLE_spec E.coord a 0 E.last
      hlast (by rw [coord_zero]; exact ha) (lt_of_not_ge h)
    exact ⟨hi.le, hl, fun _ => hu⟩

theorem lower_exact (E : Env) (q : ℚ) : E.coord (E.lower |q|) = |q| ↔ E.OnGrid q := by
  obtain ⟨hl, ha, hb⟩ := lower_spec E (abs_nonneg q)
  refine ⟨fun h => ⟨_, hl, h⟩, ?_⟩
  rintro ⟨i, hi, he⟩
  apply le_antisymm ha
  have le : i ≤ E.lower |q| := by
    by_contra! lt
    exact (not_lt_of_ge ((coord_strictMono E).monotone (Nat.succ_le_of_lt lt) |>.trans_eq he))
      (hb (lt.trans_le hi))
  exact he.symm.le.trans ((coord_strictMono E).monotone le)

/-- The final field split loses no high bits and cannot reach a special pattern. -/
theorem ofRat_fields (E : Env) (q : ℚ) :
    let x := ofRat E q
    let i := E.lower |q|
    x.near.toRat = E.coord i ∧ x.far.toRat = E.coord (i + 1) ∧
      x.kind = if E.coord i = |q| then .point else if i = E.last then .ray else .gap := by
  let i := E.lower |q|
  let b := 2 ^ (2 ^ E.fs)
  let c := 2 ^ (2 ^ E.es)
  have hb : 2 ≤ b := base_ge_two E.fs
  have hc : 2 ≤ c := base_ge_two E.es
  have hi : i ≤ E.last := (lower_spec E (abs_nonneg q)).1
  have hd := Nat.mod_add_div' i b
  have hl : E.last = (c - 1) * b + (b - 2) := rfl
  obtain ⟨he, hf⟩ : E.last / b = c - 1 ∧ E.last % b = b - 2 := last_fields E
  have bound : i / b ≤ c - 1 := he ▸ Nat.div_le_div_right hi
  have small : (i / b) % c = i / b := Nat.mod_eq_of_lt (by omega)
  have finite : ¬ (i / b = c - 1 ∧ i % b = b - 1) := by
    rintro ⟨h, _⟩
    rw [h] at hd
    omega
  have last : (i / b = c - 1 ∧ i % b = b - 2) ↔ i = E.last := by
    constructor
    · rintro ⟨h, _⟩
      rw [h] at hd
      omega
    · intro h
      rw [h]
      exact ⟨he, hf⟩
  dsimp only [i, b, c] at small finite last
  simp only [ofRat, near, far, kind, small, and_true, ↓reduceIte, finite, last,
    decide_eq_true_eq, ite_not, coord_next]
  rfl

private theorem full_point_onGrid (E : Env) (q : ℚ) (x : Word E)
    (hw : x.w = 2 ^ E.es) (ht : x.t = 2 ^ E.fs) (hk : x.kind = .point)
    (hv : x.near.toRat = |q|) : E.OnGrid q := by
  let b := 2 ^ x.t
  let c := 2 ^ x.w
  have hb : 2 ≤ b := Nat.pow_le_pow_right (n := 2) (by decide) x.ht.1
  have hc : 2 ≤ c := Nat.pow_le_pow_right (n := 2) (by decide) x.hw.1
  have he : x.exp < c := x.he
  have hf : x.frac < b := x.hf
  let i := x.exp * b + x.frac
  have hi : i / b = x.exp ∧ i % b = x.frac :=
    (Nat.div_mod_unique (by omega)).mpr ⟨by simp [i, Nat.add_comm, Nat.mul_comm], hf⟩
  refine ⟨i, ?_, ?_⟩
  · rw [Env.last, ← hw, ← ht]
    change x.exp * b + x.frac ≤ (c - 1) * b + (b - 2)
    by_cases top : x.exp = c - 1
    · have h : x.frac ≠ b - 1 := by
        intro h
        simp only [kind, ← hw, ← ht, top, h, b, c, and_self, ↓reduceIte] at hk
        split at hk <;> contradiction
      rw [top]
      omega
    · have h := Nat.mul_le_mul_right b (show x.exp + 1 ≤ c - 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at h
      omega
  · dsimp only [Env.coord]
    rw [← hw, ← ht, hi.1, hi.2]
    exact hv

theorem onGrid_iff (E : Env) (q : ℚ) :
    E.OnGrid q ↔ ∃ x : Word E, x.w = 2 ^ E.es ∧ x.t = 2 ^ E.fs ∧
      x.kind = .point ∧ x.sign = decide (q < 0) ∧ x.near.toRat = |q| := by
  constructor
  · intro h
    have he := (lower_exact E q).mpr h
    obtain ⟨hn, _, hk⟩ := ofRat_fields E q
    exact ⟨ofRat E q, rfl, rfl, by rw [hk, ite_eq_left he], rfl, hn.trans he⟩
  · rintro ⟨x, hw, ht, hk, _, hv⟩
    exact full_point_onGrid E q x hw ht hk hv

end Silmaril.Proofs.Numeric.Unum.TypeI.Literal
