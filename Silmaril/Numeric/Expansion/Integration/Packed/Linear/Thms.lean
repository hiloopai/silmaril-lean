module

public import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Defs
public import Silmaril.Numeric.Expansion.Integration.Packed.Thms
public import Silmaril.Numeric.Expansion.Linear.Thms
import Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear.Shape
import Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear.Scale

/-! Exact values and lengths on success. Compression proves shape from input
nonoverlap alone. General sum and scale check shape on the result. -/

public section

namespace Silmaril.Numeric.Expansion.Integration.Packed.Linear

open Ieee754
open Expansion.Linear (FastExact FastGaps TightHigh SumZero Level Shape Disjoint
  call? fastSumRaw? scaleRaw? compressRaw? merge)

variable {x y a : Binary64} {p : Pair Binary64} {xs ys zs : List Binary64} {k : Level}

/-! ## Local contracts -/

theorem index_le (hx : Finite x) (hy : Finite y) :
    x.magnitudeIndex ≤ y.magnitudeIndex ↔ |ops.val x| ≤ |ops.val y| :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.index_le hx hy

theorem call_eq_fast (x y : Binary64) : call? ops fastCore? x y = fast? x y :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.call_eq_fast x y

theorem fast_spec (h : fast? x y = some p) :
    Finite x ∧ Finite y ∧ |ops.val y| ≤ |ops.val x| ∧ p.hi = x + y ∧
      (EFT.Add.Sum.mk p.hi p.lo).Exact (ops.val x + ops.val y) :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.fast_spec h

theorem fastExact : FastExact ops fastCore? :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.fastExact

theorem fastGaps : FastGaps ops fastCore? bands :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.fastGaps

theorem tightHigh : TightHigh ops bands :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.tightHigh

theorem sumZero : SumZero ops :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.sumZero

/-- A midpoint moves the chosen coefficient to the next coarser lattice. -/
theorem rounded_gap {f : Std.BinFormat} {t r : ℚ} (hr : EFT.Add.Rounded f t r) :
    ∃ d : ℤ, EFT.Product.Multiple d r ∧ |t - r| < (2 : ℚ) ^ (d - 1) :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.rounded_gap hr

theorem sum_gap (h : ops.twoSum x y = some p) (hl : ops.val p.lo ≠ 0) :
    bands.high p.lo < bands.low p.hi :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.sum_gap h hl

theorem product_gap (h : ops.twoProduct x y = some p)
    (hh : ops.val p.hi ≠ 0) (hl : ops.val p.lo ≠ 0) : bands.high p.lo < bands.low p.hi :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.product_gap h hh hl

theorem fused_gap (h : fusedOps.twoProduct x y = some p)
    (hh : ops.val p.hi ≠ 0) (hl : ops.val p.lo ≠ 0) : bands.high p.lo < bands.low p.hi :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.fused_gap h hh hl

/-! ## Compression without output validation -/

theorem compressRaw_nonadjacent (hn : Normal ops bands xs)
    (h : compressRaw? ops fastCore? xs = some zs) : Shape ops bands .nonadjacent zs :=
  Expansion.Linear.compressRaw_nonadjacent fits tightHigh fastExact fastGaps hn h

theorem compress_iff :
    compress? xs = some zs ↔ Normal ops bands xs ∧ compressRaw? ops fastCore? xs = some zs :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.compress_iff

theorem compress_eq_checked (xs : List Binary64) :
    compress? xs = Expansion.Linear.compress? ops fastCore? bands xs :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.compress_eq_checked xs

theorem compress_spec (h : compress? xs = some zs) :
    value ops zs = value ops xs ∧ zs.length ≤ xs.length ∧ Shape ops bands .nonadjacent zs := by
  obtain ⟨hn, hr⟩ := compress_iff.mp h
  exact ⟨Expansion.Linear.compressRaw_value fastExact hr, Expansion.Linear.compressRaw_length hr,
    compressRaw_nonadjacent hn hr⟩

/-! ## General sum and scale with shape validation -/

theorem fastSum_spec (h : fastSum? xs ys = some zs) :
    value ops zs = value ops xs + value ops ys ∧ zs.length ≤ xs.length + ys.length ∧
      Shape ops bands .strong zs :=
  Expansion.Linear.fastSum_spec sumExact fastExact h

theorem scale_spec (h : scale? k xs a = some zs) :
    value ops zs = value ops xs * ops.val a ∧ zs.length ≤ 2 * xs.length ∧ Shape ops bands k zs := by
  unfold scale? at h
  split at h <;> try contradiction
  exact Expansion.Linear.scale_spec sumExact productExact fastExact h

theorem scaleFused_spec (h : scaleFused? k xs a = some zs) :
    value ops zs = value ops xs * ops.val a ∧ zs.length ≤ 2 * xs.length ∧ Shape ops bands k zs :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.scaleFused_spec h

theorem sign_eq (hn : Shape ops bands k xs) :
    sign xs = if value ops xs < 0 then .lt else if 0 < value ops xs then .gt else .eq :=
  Packed.sign_eq (Expansion.Linear.shape_normal hn)

/-! ## Shape derived from incoming streams without output validation -/

theorem fastSumRaw_normal (hd : Disjoint ops bands (merge ops xs ys).tail)
    (h : fastSumRaw? ops fastCore? xs ys = some zs) : Normal ops bands zs :=
  Expansion.Linear.fastSumRaw_normal sumSeparated sumZero
    (Expansion.Linear.fastGaps_separated fastGaps) hd h

theorem fastSumRaw_nonadjacent (hd : Disjoint ops spaced (merge ops xs ys).tail)
    (h : fastSumRaw? ops fastCore? xs ys = some zs) : Shape ops bands .nonadjacent zs :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.fastSumRaw_nonadjacent hd h

theorem scaleRaw_normal (hd : ∀ ws, components? ops a xs = some ws → Disjoint ops bands ws)
    (h : scaleRaw? ops fastCore? xs a = some zs) : Normal ops bands zs :=
  Expansion.Linear.scaleRaw_normal sumSeparated sumZero
    (Expansion.Linear.fastGaps_separated fastGaps) hd h

theorem scaleFusedRaw_normal
    (hd : ∀ ws, components? fusedOps a xs = some ws → Disjoint ops bands ws)
    (h : scaleRaw? fusedOps fastCore? xs a = some zs) : Normal ops bands zs :=
  Expansion.Linear.scaleRaw_normal (o := fusedOps) fused_sumSeparated sumZero
    (Expansion.Linear.fastGaps_separated fastGaps) hd h

theorem scaleRaw_nonadjacent (hd : ∀ ws, components? ops a xs = some ws → Disjoint ops spaced ws)
    (h : scaleRaw? ops fastCore? xs a = some zs) : Shape ops bands .nonadjacent zs :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.scaleRaw_nonadjacent hd h

theorem scaleFusedRaw_nonadjacent
    (hd : ∀ ws, components? fusedOps a xs = some ws → Disjoint ops spaced ws)
    (h : scaleRaw? fusedOps fastCore? xs a = some zs) : Shape ops bands .nonadjacent zs :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.scaleFusedRaw_nonadjacent hd h

/-! ## Scale with input spacing alone -/

theorem scaleRaw_spaced (hs : ScaleSpaced xs a)
    (h : scaleRaw? ops fastCore? xs a = some zs) : Shape ops bands .nonadjacent zs :=
  scaleRaw_nonadjacent (fun _ => Proofs.Numeric.Expansion.Integration.Packed.Linear.product_stream hs) h

theorem scaleFusedRaw_spaced (hs : ScaleSpaced xs a)
    (h : scaleRaw? fusedOps fastCore? xs a = some zs) : Shape ops bands .nonadjacent zs :=
  scaleFusedRaw_nonadjacent (fun _ => Proofs.Numeric.Expansion.Integration.Packed.Linear.fused_stream hs) h

theorem scaleRaw_singleton (h : scaleRaw? ops fastCore? [x] a = some zs) :
    Shape ops bands .nonadjacent zs :=
  scaleRaw_spaced (by simp [ScaleSpaced]) h

theorem scaleFusedRaw_singleton (h : scaleRaw? fusedOps fastCore? [x] a = some zs) :
    Shape ops bands .nonadjacent zs :=
  scaleFusedRaw_spaced (by simp [ScaleSpaced]) h

end Silmaril.Numeric.Expansion.Integration.Packed.Linear
