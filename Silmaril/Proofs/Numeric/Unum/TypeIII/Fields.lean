module

public import Silmaril.Numeric.Unum.TypeIII.Defs

/-! Size invariants and ordering of the variable-length regime and its suffix. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeIII

open Silmaril.Numeric.Unum.TypeIII

private theorem scan_bounds (ones : Bool) (b u : Nat) (hu : u < 2 ^ b) :
    let f := Fields.scan ones b u
    (if ones then 0 ≤ f.regime else f.regime < 0) ∧
      f.runLength ≤ b + 1 ∧ f.suffixBits = b - f.runLength ∧ f.suffix < 2 ^ f.suffixBits := by
  induction b generalizing u with
  | zero => cases ones <;> simp [Fields.scan, Fields.runLength]
  | succ b ih =>
    rw [Nat.pow_succ] at hu
    by_cases h : u < 2 ^ b
    · cases ones
      · specialize ih u h
        simp [Fields.scan, Fields.runLength, h] at ih ⊢
        split at ih <;> split <;> omega
      · simp [Fields.scan, Fields.runLength, h]
    · have h' : u - 2 ^ b < 2 ^ b := by omega
      cases ones
      · simp [Fields.scan, Fields.runLength, h, h']
      · specialize ih (u - 2 ^ b) h'
        simp [Fields.scan, Fields.runLength, h] at ih ⊢
        split at ih <;> split <;> omega

theorem read_bounds (b u : Nat) (hu : u < 2 ^ (b + 1)) :
    let f := Fields.read b u
    f.runLength ≤ b + 1 ∧ f.suffixBits = b - f.runLength ∧ f.suffix < 2 ^ f.suffixBits := by
  rw [Nat.pow_succ] at hu
  unfold Fields.read
  split
  · exact (scan_bounds false b u (by assumption)).2
  · exact (scan_bounds true b _ (by omega)).2

/-- Within a fixed width, equal regimes leave equal numbers of bits. -/
private def precedes (f g : Fields) : Prop :=
  f.regime < g.regime ∨
    f.regime = g.regime ∧ f.suffixBits = g.suffixBits ∧ f.suffix < g.suffix

private theorem scan_order (ones : Bool) (b u v : Nat) (hlt : u < v) (hv : v < 2 ^ b) :
    precedes (Fields.scan ones b u) (Fields.scan ones b v) := by
  induction b generalizing u v with
  | zero => omega
  | succ b ih =>
    rw [Nat.pow_succ] at hv
    by_cases hi : v < 2 ^ b
    · have lo : u < 2 ^ b := by omega
      specialize ih u v hlt hi
      cases ones <;> simp [Fields.scan, precedes, hi, lo] at ih ⊢ <;> omega
    · have hv' : v - 2 ^ b < 2 ^ b := by omega
      by_cases lo : u < 2 ^ b
      · have h₁ := (scan_bounds false b u lo).1
        have h₂ := (scan_bounds true b _ hv').1
        cases ones <;> simp [Fields.scan, precedes, hi, lo] at h₁ h₂ ⊢ <;> omega
      · specialize ih (u - 2 ^ b) (v - 2 ^ b) (by omega) hv'
        cases ones <;> simp [Fields.scan, precedes, hi, lo] at ih ⊢ <;> omega

private theorem read_order (b u v : Nat) (hlt : u < v) (hv : v < 2 ^ (b + 1)) :
    precedes (Fields.read b u) (Fields.read b v) := by
  rw [Nat.pow_succ] at hv
  unfold Fields.read
  by_cases hi : v < 2 ^ b
  · rw [ite_eq_left (show u < 2 ^ b by omega), ite_eq_left hi]
    exact scan_order false b u v hlt hi
  · have hv' : v - 2 ^ b < 2 ^ b := by omega
    rw [ite_eq_right hi]
    split
    · exact Or.inl (Int.lt_of_lt_of_le (scan_bounds false b _ (by assumption)).1
        (scan_bounds true b _ hv').1)
    · exact scan_order true b _ _ (by omega) hv'

theorem exponent_lt_four (f : Fields) (h : f.suffix < 2 ^ f.suffixBits) :
    f.exponent < 4 := by
  unfold Fields.exponent Fields.fractionBits
  match he : f.suffixBits with
  | 0 => simp [he] at h ⊢; omega
  | 1 => simp [he] at h ⊢; omega
  | m + 2 =>
    rw [he, Nat.pow_succ, Nat.pow_succ] at h
    simp only [Nat.add_sub_cancel, Nat.sub_eq_zero_of_le (show 2 ≤ m + 2 by omega),
      Nat.pow_zero, Nat.mul_one]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    omega

private theorem suffix_order (f g : Fields) (hb : f.suffixBits = g.suffixBits)
    (h : f.suffix < g.suffix) :
    f.exponent < g.exponent ∨ f.exponent = g.exponent ∧ f.numerator < g.numerator := by
  have hm : f.fractionBits = g.fractionBits := congrArg (· - 2) hb
  unfold Fields.exponent Fields.numerator
  rw [hm, hb]
  let d := 2 ^ g.fractionBits
  have hle : f.suffix / d ≤ g.suffix / d := Nat.div_le_div_right (Nat.le_of_lt h)
  by_cases eq : f.suffix / d = g.suffix / d
  · have hx := Nat.mod_add_div f.suffix d
    have hy := Nat.mod_add_div g.suffix d
    rw [eq] at hx
    dsimp [d] at eq hx hy
    exact .inr ⟨by rw [eq], by omega⟩
  · have hlt : f.suffix / d < g.suffix / d := by omega
    exact .inl (Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _))

theorem scale_order (b u v : Nat) (hlt : u < v) (hv : v < 2 ^ (b + 1)) :
    let f := Fields.read b u
    let g := Fields.read b v
    f.scale false < g.scale false ∨
      f.scale false = g.scale false ∧ f.fractionBits = g.fractionBits ∧
        f.numerator < g.numerator := by
  simp only [Fields.scale, Bool.false_eq_true, ↓reduceIte]
  rcases read_order b u v hlt hv with hr | ⟨hr, hb, hs⟩
  · have he := exponent_lt_four _ (read_bounds b u (by omega)).2.2
    left; omega
  · rcases suffix_order _ _ hb hs with he | ⟨he, hn⟩
    · left; omega
    · exact .inr ⟨by rw [hr, he], congrArg (· - 2) hb, hn⟩

end Silmaril.Proofs.Numeric.Unum.TypeIII
