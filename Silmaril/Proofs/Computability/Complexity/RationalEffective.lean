module

public import Silmaril.Computability.Complexity.RationalEffective.Defs
public import Silmaril.Computability.Complexity.Rational.Thms
public import Silmaril.Computability.Complexity.Family.Thms

/-! Proofs for `Silmaril.Computability.Complexity.RationalEffective.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Computability.Complexity.RationalEffective

open Silmaril.Computability.Complexity.ClassSet

theorem preimageClosed {f : Nat → Nat} (hf : Computable f) :
    PreimageClosed computablePredClass f := by
  rintro L hL
  obtain ⟨w, hw, hspec⟩ := ComputablePred.computable_iff.mp
    (computableSet_iff_pred.mp hL)
  apply computableSet_iff_pred.mpr
  rw [ComputablePred.computable_iff]
  refine ⟨fun n => w (f n), hw.comp hf, funext fun n => ?_⟩
  exact congrFun hspec (f n)

theorem natRetract_primrec : Primrec natRetract :=
  Primrec.nat_div.comp (Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
    (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair))

theorem natRange_primrec : PrimrecPred (· ∈ natRange) := by
  have : PrimrecPred fun m : Nat => m.unpair.1 % 2 = 0 ∧ (m.unpair.1 / 2) % (m.unpair.2 + 1) = 0 :=
    PrimrecPred.and
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
        (Primrec.const 0))
      (Primrec.eq.comp (Primrec.nat_mod.comp
        (Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair))) (Primrec.const 0))
  exact this.of_eq fun m => by simp [natRange, Nat.dvd_iff_mod_eq_zero]

theorem retractClosed : RetractClosed computablePredClass natRange natRetract := by
  rintro L hL
  obtain ⟨w, hw, hspec⟩ := ComputablePred.computable_iff.mp
    (computableSet_iff_pred.mp hL)
  obtain ⟨r, hr, hrange⟩ := ComputablePred.computable_iff.mp
    natRange_primrec.computablePred
  apply computableSet_iff_pred.mpr
  rw [ComputablePred.computable_iff]
  refine ⟨fun m => r m && w (natRetract m),
    Primrec.and.to_comp.comp hr (hw.comp natRetract_primrec.to_comp), funext fun m => ?_⟩
  change (m ∈ natRange ∧ natRetract m ∈ L) = _
  rw [Bool.and_eq_true]
  rw [congrFun hrange m, congrFun hspec (natRetract m)]

theorem natCode_primrec : Primrec natCode :=
  Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 0)

theorem decodeRat_lt_iff (r : ℚ) (m : Nat) :
    decodeRat m < r ↔ decodeInt m.unpair.1 * r.den < r.num * (m.unpair.2 + 1) := by
  have hB : (0 : ℚ) < (m.unpair.2 : ℚ) + 1 := by positivity
  have hD : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  rw [decodeRat, div_lt_iff₀ hB]
  conv_lhs => rw [← Rat.num_div_den r]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hD]
  exact_mod_cast Iff.rfl

/-- Nat-only form of `decodeRat m < r` for nonnegative numerators. -/
def LtNonneg (r : ℚ) (m : Nat) : Prop :=
  m.unpair.1 % 2 ≠ 0 ∨ m.unpair.1 / 2 * r.den < r.num.toNat * (m.unpair.2 + 1)

/-- Nat-only form of `decodeRat m < r` for negative numerators. -/
def LtNeg (r : ℚ) (m : Nat) : Prop :=
  m.unpair.1 % 2 ≠ 0 ∧ r.num.natAbs * (m.unpair.2 + 1) < (m.unpair.1 / 2 + 1) * r.den

theorem ltNonneg_iff {r : ℚ} (hr : 0 ≤ r.num) (m : Nat) : LtNonneg r m ↔ decodeRat m < r := by
  rw [decodeRat_lt_iff]
  have hd : (0 : ℤ) < r.den := by exact_mod_cast r.den_pos
  have hn : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hr
  unfold LtNonneg decodeInt
  split_ifs with even
  · simp only [even, ne_eq, not_true_eq_false, false_or]
    rw [← hn]
    exact_mod_cast Iff.rfl
  · simp only [ne_eq, even, not_false_eq_true, true_or, true_iff]
    have h1 : (-((m.unpair.1 / 2 : Nat) : ℤ) - 1) * r.den < 0 :=
      mul_neg_of_neg_of_pos (by omega) hd
    have h2 : 0 ≤ r.num * ((m.unpair.2 : ℤ) + 1) := mul_nonneg hr (by omega)
    exact_mod_cast h1.trans_le h2

theorem ltNeg_iff {r : ℚ} (hr : r.num < 0) (m : Nat) : LtNeg r m ↔ decodeRat m < r := by
  rw [decodeRat_lt_iff]
  have hd : (0 : ℤ) < r.den := by exact_mod_cast r.den_pos
  have hn : (r.num.natAbs : ℤ) = -r.num := by omega
  unfold LtNeg decodeInt
  split_ifs with even
  · simp only [even, ne_eq, not_true_eq_false, false_and, false_iff, not_lt]
    have h1 : 0 ≤ ((m.unpair.1 / 2 : Nat) : ℤ) * r.den := mul_nonneg (by omega) hd.le
    have h2 : r.num * ((m.unpair.2 : ℤ) + 1) < 0 := mul_neg_of_neg_of_pos hr (by omega)
    exact_mod_cast h2.le.trans h1
  · simp only [ne_eq, even, not_false_eq_true, true_and]
    have key : (-((m.unpair.1 / 2 : Nat) : ℤ) - 1) * r.den < r.num * ((m.unpair.2 : ℤ) + 1) ↔
        (r.num.natAbs : ℤ) * ((m.unpair.2 : ℤ) + 1) < (((m.unpair.1 / 2 : Nat) : ℤ) + 1) * r.den := by
      rw [hn]; constructor <;> intro h <;> linarith
    rw [key]
    exact_mod_cast Iff.rfl

theorem ratCut_computable (r : ℚ) : ComputablePred (· ∈ natCut decodeRat r) := by
  rw [natCut_ratCast]
  have a : Primrec fun m : Nat => m.unpair.1 := Primrec.fst.comp Primrec.unpair
  have b1 : Primrec fun m : Nat => m.unpair.2 + 1 := Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)
  have half : Primrec fun m : Nat => m.unpair.1 / 2 := Primrec.nat_div.comp a (Primrec.const 2)
  have odd : PrimrecPred fun m : Nat => m.unpair.1 % 2 ≠ 0 :=
    (Primrec.eq.comp (Primrec.nat_mod.comp a (Primrec.const 2)) (Primrec.const 0)).not
  rcases le_or_gt 0 r.num with hr | hr
  · have : PrimrecPred (LtNonneg r) := odd.or <| Primrec.nat_lt.comp
      (Primrec.nat_mul.comp half (Primrec.const _)) (Primrec.nat_mul.comp (Primrec.const _) b1)
    exact this.computablePred.of_eq fun m => ltNonneg_iff hr m
  · have : PrimrecPred (LtNeg r) := odd.and <| Primrec.nat_lt.comp
      (Primrec.nat_mul.comp (Primrec.const _) b1)
      (Primrec.nat_mul.comp (Primrec.succ.comp half) (Primrec.const _))
    exact this.computablePred.of_eq fun m => ltNeg_iff hr m

theorem decodeInt_signed (s n : Nat) :
    decodeInt (if s = 0 then 2 * n else 2 * n - 1) = if s = 0 then (n : ℤ) else -(n : ℤ) := by
  unfold decodeInt
  split_ifs <;> omega

theorem decodeRat_signedToRat (m : Nat) : decodeRat (signedToRat m) = decodeRatSigned m := by
  simp only [decodeRat, signedToRat, decodeRatSigned, Nat.unpair_pair, decodeInt_signed]
  split_ifs <;> simp

theorem decodeInt_eq_signed (a : Nat) :
    decodeInt a = if a % 2 = 0 then ((a / 2 + a % 2 : Nat) : ℤ) else -((a / 2 + a % 2 : Nat) : ℤ) := by
  unfold decodeInt
  split_ifs <;> omega

theorem decodeRatSigned_ratToSigned (m : Nat) : decodeRatSigned (ratToSigned m) = decodeRat m := by
  simp only [decodeRat, ratToSigned, decodeRatSigned, Nat.unpair_pair, decodeInt_eq_signed]
  split_ifs <;> simp only [Int.cast_natCast, Int.cast_neg]

theorem signedToRat_primrec : Primrec signedToRat := by
  have s : Primrec fun m : Nat => m.unpair.1 := Primrec.fst.comp Primrec.unpair
  have n : Primrec fun m : Nat => m.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have d : Primrec fun m : Nat => m.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have twice : Primrec fun m : Nat => 2 * m.unpair.2.unpair.1 :=
    Primrec.nat_mul.comp (Primrec.const 2) n
  exact Primrec₂.natPair.comp (Primrec.ite (Primrec.eq.comp s (Primrec.const 0)) twice
    (Primrec.nat_sub.comp twice (Primrec.const 1))) d

theorem ratToSigned_primrec : Primrec ratToSigned := by
  have a : Primrec fun m : Nat => m.unpair.1 := Primrec.fst.comp Primrec.unpair
  have b : Primrec fun m : Nat => m.unpair.2 := Primrec.snd.comp Primrec.unpair
  have amod : Primrec fun m : Nat => m.unpair.1 % 2 := Primrec.nat_mod.comp a (Primrec.const 2)
  exact Primrec₂.natPair.comp amod (Primrec₂.natPair.comp
    (Primrec.nat_add.comp (Primrec.nat_div.comp a (Primrec.const 2)) amod) b)

end Silmaril.Proofs.Computability.Complexity.RationalEffective
