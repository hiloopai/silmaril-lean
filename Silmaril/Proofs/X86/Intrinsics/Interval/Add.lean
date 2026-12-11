module

public import Silmaril.X86.Intrinsics.Interval.Defs
public import Silmaril.X86.Intrinsics.FP.Thms
public import Silmaril.Numeric.Interval.Arithmetic.Thms
public import Silmaril.Numeric.Interval.Reflection.Thms

public section

namespace Silmaril.Proofs.X86.Intrinsics.IntervalAdd

open Silmaril.Numeric Silmaril.Numeric.Ieee754
open Silmaril.X86.Intrinsics Silmaril.X86.Intrinsics.IntervalAdd

variable {F : Std.Interchange}

theorem decode_encode (p : Slots F) (l u : Binary F) :
    decode p (encode p l u) = .cc l u := by
  simp [IntervalAdd.decode, encode, Ne.symm p.distinct]

private theorem eval_add {x y : Binary F} {s t : Bool} {a b : ℚ}
    (hx : x.datum = .fin s a) (hy : y.datum = .fin t b) :
    FP.Op.add.eval .towardPositive x y = Binary.addWith .towardPositive x y := by
  apply FP.ofOutcome_runOp
  change (Std.deliverQ F.fmt .afterRounding .towardPositive
    (Std.exactAdd .towardPositive x.datum y.datum)).1.isNaN = false
  rw [hx, hy]
  change (Std.deliverQ _ _ _ (Std.ofSigned _ _)).1.isNaN = false
  unfold Std.ofSigned
  split <;> simp only [Std.deliverQ, Std.roundQ, Std.overflowResult] <;> split_ifs <;> rfl

theorem packed_eq_scalar (p : Slots F) {l u v w : Binary F} {ab cd : ℚ × ℚ}
    (hi : Interval.finiteBounds? l u = some ab) (hj : Interval.finiteBounds? v w = some cd) :
    packed p l u v w = scalar l u v w := by
  unfold Interval.finiteBounds? at hi hj
  split at hi <;> try contradiction
  rename_i s m t n hl hu
  split at hj <;> try contradiction
  rename_i a b c d hv hw
  have hlow := eval_add (x := -l) (y := -v)
    (show (-l).datum = .fin (!s) m by rw [Interval.datum_neg, hl]; rfl)
    (show (-v).datum = .fin (!a) b by rw [Interval.datum_neg, hv]; rfl)
  have hhigh := eval_add hu hw
  obtain ⟨he, hf⟩ := Interval.reflected_add hl hv
  unfold packed scalar
  dsimp only
  congr 1
  · simp only [IntervalAdd.decode, FP.read_arith, encode, FP.read_pack, ↓reduceIte,
      Ne.symm p.distinct, hlow, hhigh, he, Binary.neg_neg]
  · apply Flags.ext
    intro e
    apply Bool.eq_iff_iff.mpr
    rw [Output.raised_iff, Flags.contains_union, Bool.or_eq_true]
    simp only [FP.flags_arith, encode, FP.read_pack]
    constructor
    · rintro ⟨i, h⟩
      by_cases h₀ : i = p.lower
      · left; simpa only [h₀, ↓reduceIte, hlow, hf] using h
      · right; simpa only [h₀, ↓reduceIte, hhigh] using h
    · rintro (h | h)
      · exact ⟨p.lower, by simpa only [↓reduceIte, hlow, hf] using h⟩
      · exact ⟨p.upper, by simpa only [Ne.symm p.distinct, ↓reduceIte, hhigh] using h⟩

theorem add_eq_scalar (p : Slots F) (i j : Interval F) :
    add p i j = guarded scalar i j := by
  unfold add guarded
  split
  · split
    · exact packed_eq_scalar p ‹_› ‹_›
    · rfl
  · rfl

theorem add_value (p : Slots F) (i j : Interval F) : (add p i j).value = i.add j := by
  rw [add_eq_scalar]
  unfold guarded
  split
  · rename_i l u v w hi hj
    simp only [Interval.add, Interval.binary, Interval.onFinite₂, hi, hj]
    cases Interval.finiteBounds? l u <;> cases Interval.finiteBounds? v w <;> rfl
  · rfl

end Silmaril.Proofs.X86.Intrinsics.IntervalAdd
