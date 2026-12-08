module

public import Silmaril.Formats.Unicode.CodePoint.Defs

/-! Proofs for `Silmaril.Formats.Unicode.CodePoint.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Unicode.CodePoint

open Silmaril.Formats.Unicode

theorem charToNat_valid (c : Char) :
    c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := by
  have h := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at h
  exact h

theorem isScalar_char (c : Char) : IsScalar c.toNat := charToNat_valid c

theorem toNat_charOfNat {n : Nat} (h : IsScalar n) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := h
  simp [Char.ofNat, hv, Char.ofNatAux, Char.toNat]

theorem isScalar_iff {n : Nat} (h : n < 0x110000) : IsScalar n ↔ ¬ IsSurrogate n := by
  unfold IsScalar IsSurrogate; omega

@[simp] theorem val_ofChar (c : Char) : (CodePoint.ofChar c).val = c.toNat := rfl

theorem ext {a b : CodePoint} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

theorem ofChar_injective : Function.Injective CodePoint.ofChar := by
  intro a b h
  have := congrArg CodePoint.val h
  simpa [Char.toNat_inj] using this

theorem not_isSurrogate_ofChar (c : Char) : ¬ (CodePoint.ofChar c).IsSurrogate := by
  have := charToNat_valid c
  simp only [CodePoint.IsSurrogate, IsSurrogate, val_ofChar]; omega

theorem toChar?_ofChar (c : Char) : (CodePoint.ofChar c).toChar? = some c := by
  have := not_isSurrogate_ofChar c
  simp only [CodePoint.IsSurrogate, val_ofChar] at this
  simp only [CodePoint.toChar?, val_ofChar, this, ite_false, Char.ofNat_toNat]

theorem toChar?_eq_some_iff {cp : CodePoint} {c : Char} :
    cp.toChar? = some c ↔ cp = CodePoint.ofChar c := by
  constructor
  · intro h
    unfold CodePoint.toChar? at h
    split at h
    · cases h
    · rename_i hs
      cases h
      apply ext
      have : IsScalar cp.val := (isScalar_iff cp.lt).mpr hs
      simp [toNat_charOfNat this]
  · rintro rfl; exact toChar?_ofChar c

theorem toChar?_eq_none_iff {cp : CodePoint} : cp.toChar? = none ↔ cp.IsSurrogate := by
  unfold CodePoint.toChar? CodePoint.IsSurrogate
  split <;> simp_all

theorem toScalars?_eq_some_iff {cps : List CodePoint} {cs : List Char} :
    toScalars? cps = some cs ↔ cps = cs.map CodePoint.ofChar := by
  unfold toScalars?
  induction cps generalizing cs with
  | nil => cases cs <;> simp
  | cons cp cps ih =>
    cases cs with
    | nil =>
      simp only [List.mapM_cons, List.map_nil, reduceCtorEq, iff_false]
      cases cp.toChar? <;> simp
      cases (cps.mapM CodePoint.toChar?) <;> simp
    | cons c cs =>
      simp only [List.mapM_cons, List.map_cons, List.cons.injEq]
      rw [← ih, ← toChar?_eq_some_iff]
      cases cp.toChar? <;> cases (cps.mapM CodePoint.toChar?) <;> simp

theorem toScalars?_map_ofChar (cs : List Char) : toScalars? (cs.map CodePoint.ofChar) = some cs :=
  toScalars?_eq_some_iff.mpr rfl

theorem toScalars?_eq_none_iff {cps : List CodePoint} :
    toScalars? cps = none ↔ ∃ cp ∈ cps, cp.IsSurrogate := by
  unfold toScalars?
  induction cps with
  | nil => simp
  | cons cp cps ih =>
    simp only [List.mapM_cons, List.mem_cons, exists_eq_or_imp]
    rw [← toChar?_eq_none_iff, ← ih]
    cases cp.toChar? <;> cases (cps.mapM CodePoint.toChar?) <;> simp

theorem toScalarsLossy_map_ofChar (cs : List Char) :
    toScalarsLossy (cs.map CodePoint.ofChar) = cs := by
  simp only [toScalarsLossy, List.map_map]
  conv => rhs; rw [← List.map_id cs]
  congr 1; funext c; simp [CodePoint.toCharLossy, toChar?_ofChar]

theorem toScalarsLossy_of_toScalars? {cps : List CodePoint} {cs : List Char}
    (h : toScalars? cps = some cs) : toScalarsLossy cps = cs := by
  rw [toScalars?_eq_some_iff.mp h, toScalarsLossy_map_ofChar]

theorem pairFree_cons_cons {a b : CodePoint} {cps : List CodePoint} :
    PairFree (a :: b :: cps) ↔
      ¬ (IsHighSurrogate a.val ∧ IsLowSurrogate b.val) ∧ PairFree (b :: cps) := by
  simp only [PairFree, pairFree, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Decidable.not_and_iff_not_or_not]

theorem pairFree_tail {a : CodePoint} {cps : List CodePoint} (h : PairFree (a :: cps)) :
    PairFree cps := by
  cases cps with
  | nil => rfl
  | cons b cps => exact (pairFree_cons_cons.mp h).2

theorem pairFree_cons_iff {a : CodePoint} {l : List CodePoint} :
    PairFree (a :: l) ↔
      (∀ b ∈ l.head?, ¬ (IsHighSurrogate a.val ∧ IsLowSurrogate b.val)) ∧ PairFree l := by
  cases l with
  | nil => simp [PairFree, pairFree]
  | cons b l => rw [pairFree_cons_cons]; simp

theorem pairFree_append {a b : List CodePoint} (ha : PairFree a) (hb : PairFree b)
    (hj : ∀ x ∈ a.getLast?, ∀ y ∈ b.head?, ¬ (IsHighSurrogate x.val ∧ IsLowSurrogate y.val)) :
    PairFree (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x a ih =>
    cases a with
    | nil =>
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq,
        forall_eq'] at hj
      exact pairFree_cons_iff.mpr ⟨hj, hb⟩
    | cons y a =>
      have hxy := (pairFree_cons_cons.mp ha).1
      refine pairFree_cons_iff.mpr ⟨?_, ih (pairFree_tail ha) ?_⟩
      · intro z hz
        have : z = y := by simpa using hz.symm
        subst this; exact hxy
      · intro u hu v hv; exact hj u (by simpa [List.getLast?_cons_cons] using hu) v hv

theorem pairFree_map_ofChar (cs : List Char) : PairFree (cs.map CodePoint.ofChar) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      refine pairFree_cons_cons.mpr ⟨?_, ih⟩
      have := charToNat_valid c
      simp only [val_ofChar, IsHighSurrogate, IsLowSurrogate]; omega

theorem supplementary_bounds {hi lo : Nat} (hh : IsHighSurrogate hi) (hl : IsLowSurrogate lo) :
    0x10000 ≤ supplementary hi lo ∧ supplementary hi lo < 0x110000 := by
  unfold IsHighSurrogate at hh; unfold IsLowSurrogate at hl; unfold supplementary; omega

end Silmaril.Proofs.Formats.Unicode.CodePoint

end
