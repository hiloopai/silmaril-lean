module

public import Silmaril.Numeric.Expansion.Linear.FastSum.Thms
public import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Thms
import Silmaril.Proofs.Numeric.Expansion.Linear.FastSum.Binary64
import Silmaril.Proofs.Numeric.Expansion.Linear.FastSum.Counterexample

/-! # A priori fast-sum contracts for packed binary64 -/

public section

namespace Silmaril.Numeric.Expansion.Linear.FastSum.Binary64

open Integration.Packed (ops bands fits sign sumExact)
open Integration.Packed.Linear (fastCore? fastExact tightHigh)

variable {xs ys zs ts : List Ieee754.Binary64}

theorem width (hn : Normal ops bands xs) : Width bands 53 xs :=
  Proofs.Numeric.Expansion.Linear.FastSum.binary64_width hn

theorem laws : Laws ops bands fastCore? 53 1 :=
  Proofs.Numeric.Expansion.Linear.FastSum.binary64_laws

/-- Standard strong input hypotheses suffice for nonoverlap without checking the output. -/
theorem normal (hx : Shape ops bands .strong xs) (hy : Shape ops bands .strong ys)
    (h : fastSumRaw? ops fastCore? xs ys = some zs) : Normal ops bands zs :=
  FastSum.normal fits tightHigh (by decide) laws.touching hx hy
    (width (shape_normal hx)) (width (shape_normal hy)) h

theorem sign_eq (hx : Shape ops bands .strong xs) (hy : Shape ops bands .strong ys)
    (h : fastSumRaw? ops fastCore? xs ys = some zs) :
    sign zs = if value ops xs + value ops ys < 0 then .lt
      else if 0 < value ops xs + value ops ys then .gt else .eq := by
  rw [Integration.Packed.sign_eq (normal hx hy h), fastSumRaw_value sumExact fastExact h]

/-- Successful compression after a successful raw sum gives an expansion
suitable for the next fast sum, with no shape checks between or after the passes. -/
theorem compressed (hx : Shape ops bands .strong xs) (hy : Shape ops bands .strong ys)
    (h : fastSumRaw? ops fastCore? xs ys = some zs) (hc : compressRaw? ops fastCore? zs = some ts) :
    value ops ts = value ops xs + value ops ys ∧ ts.length ≤ xs.length + ys.length ∧
      Shape ops bands .nonadjacent ts :=
  ⟨(compressRaw_value fastExact hc).trans (fastSumRaw_value sumExact fastExact h),
   (compressRaw_length hc).trans (fastSumRaw_length h),
   Integration.Packed.Linear.compressRaw_nonadjacent (normal hx hy h) hc⟩

theorem nonadjacent_of_budget (hm : Budget ops bands 52 0 (merge ops xs ys))
    (h : fastSumRaw? ops fastCore? xs ys = some zs) : Shape ops bands .nonadjacent zs :=
  FastSum.nonadjacent_of_budget fits laws hm h

theorem nonadjacent (hx : Shape ops bands .strong xs) (hy : Shape ops bands .strong ys)
    (wx : Width bands 52 xs) (wy : Width bands 52 ys)
    (h : fastSumRaw? ops fastCore? xs ys = some zs) : Shape ops bands .nonadjacent zs :=
  FastSum.nonadjacent fits tightHigh (by decide) laws hx hy wx wy h

theorem checked_eq_raw (hx : Shape ops bands .strong xs) (hy : Shape ops bands .strong ys)
    (wx : Width bands 52 xs) (wy : Width bands 52 ys) :
    Integration.Packed.Linear.fastSum? xs ys = fastSumRaw? ops fastCore? xs ys :=
  FastSum.checked_eq_raw fits laws hx hy (merge_budget fits tightHigh (by decide) hx hy wx wy)

/-- Strong preservation fails even with nonadjacent inputs, normal finite
arithmetic, exact transforms and nearest-even rounding. -/
theorem counterexample :
    ∃ xs ys zs : List Ieee754.Binary64,
      xs.map ops.val = [1/2, 2^53 + 6] ∧ ys.map ops.val = [1/2, -(2^53 + 14)] ∧
      zs.map ops.val = [-1, -6] ∧
      Shape ops bands .nonadjacent xs ∧ Shape ops bands .nonadjacent ys ∧
      fastSumRaw? ops fastCore? xs ys = some zs ∧ Normal ops bands zs ∧
      ¬Shape ops bands .strong zs :=
  Proofs.Numeric.Expansion.Linear.FastSum.counterexample

end Silmaril.Numeric.Expansion.Linear.FastSum.Binary64
