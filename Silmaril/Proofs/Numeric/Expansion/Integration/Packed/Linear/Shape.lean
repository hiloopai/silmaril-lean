module

public import Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear.Transforms
import Silmaril.Numeric.Expansion.Linear.Thms
import Silmaril.Numeric.Expansion.Integration.Packed.Thms

/-! Derive strict gaps by applying the disjoint stream laws with padded bands. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Integration.Packed Silmaril.Numeric.Expansion.Integration.Packed.Linear
open Silmaril.Numeric.Expansion.Linear (Shape Disjoint FastGaps)

variable {xs ys zs : List Binary64} {a : Binary64}

private theorem spaced_sum : SumSeparated ops spaced := by
  intro x y p h
  obtain ⟨hh, hl, hg⟩ := sumSeparated x y p h
  refine ⟨hh, hl, fun hn => ?_⟩
  obtain ⟨hh, _, ht⟩ := hg hn
  have hs := sum_gap h hn
  exact ⟨hh, by unfold spaced; dsimp; omega, by unfold spaced; dsimp; omega⟩

private theorem spaced_fast : SumSeparated (Expansion.Linear.upOps ops fastCore?) spaced := by
  intro q x p h
  obtain ⟨ho, hp⟩ := Expansion.Linear.call_iff.mp h
  obtain ⟨hh, hl, hg⟩ := fastGaps _ _ _ ho hp
  change Separated ops spaced q x p
  refine ⟨hh.imp_right Or.symm, hl.imp_right Or.symm, fun hn => ?_⟩
  obtain ⟨hnz, hs, ht⟩ := hg hn
  exact ⟨hnz, by unfold spaced; dsimp; omega, by unfold spaced; dsimp; omega⟩

private theorem nonadjacent (h : Normal ops spaced xs) : Shape ops bands .nonadjacent xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, hr, ht⟩ := normal_cons.mp h
    have hw : bands.low x < bands.high x := by unfold bands; dsimp; omega
    refine ⟨hx, hw, ?_, by simp, ih ht⟩
    intro y hy
    have he : bands.high x + 1 ≤ bands.low y := hr y hy
    exact .inl (by omega)

theorem fastSumRaw_nonadjacent (hd : Disjoint ops spaced (Expansion.Linear.merge ops xs ys).tail)
    (h : Expansion.Linear.fastSumRaw? ops fastCore? xs ys = some zs) :
    Shape ops bands .nonadjacent zs :=
  nonadjacent (Expansion.Linear.fastSumRaw_normal spaced_sum sumZero spaced_fast hd h)

theorem scaleRaw_nonadjacent (hd : ∀ ws, components? ops a xs = some ws → Disjoint ops spaced ws)
    (h : Expansion.Linear.scaleRaw? ops fastCore? xs a = some zs) :
    Shape ops bands .nonadjacent zs :=
  nonadjacent (Expansion.Linear.scaleRaw_normal spaced_sum sumZero spaced_fast hd h)

theorem scaleFusedRaw_nonadjacent
    (hd : ∀ ws, components? fusedOps a xs = some ws → Disjoint ops spaced ws)
    (h : Expansion.Linear.scaleRaw? fusedOps fastCore? xs a = some zs) :
    Shape ops bands .nonadjacent zs :=
  nonadjacent (Expansion.Linear.scaleRaw_normal (o := fusedOps) spaced_sum sumZero spaced_fast hd h)

theorem compress_iff :
    Integration.Packed.Linear.compress? xs = some zs ↔
      Normal ops bands xs ∧ Expansion.Linear.compressRaw? ops fastCore? xs = some zs := by
  unfold Integration.Packed.Linear.compress?
  split_ifs with hv
  · have hn := Expansion.Linear.shape_normal (Expansion.Linear.valid_iff.mp hv)
    rw [and_iff_right hn]
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [Expansion.Linear.compressRaw_eq_passes fits tightHigh fastExact fastGaps hn]
      rfl
  · have hn : ¬ Normal ops bands xs := fun h =>
      hv (Expansion.Linear.valid_iff.mpr (Expansion.Linear.normal_shape fits h))
    simp [hn]

theorem compress_eq_checked (xs : List Binary64) :
    Integration.Packed.Linear.compress? xs = Expansion.Linear.compress? ops fastCore? bands xs := by
  apply Option.ext
  intro zs
  rw [compress_iff, Expansion.Linear.compress_iff]
  constructor
  · rintro ⟨hn, hr⟩
    exact ⟨Expansion.Linear.normal_shape fits hn, hr,
      Expansion.Linear.compressRaw_nonadjacent fits tightHigh fastExact fastGaps hn hr⟩
  · rintro ⟨hn, hr, _⟩
    exact ⟨Expansion.Linear.shape_normal hn, hr⟩

private theorem fused_shape {k : Expansion.Linear.Level} (xs : List Binary64) :
    Shape fusedOps bands k xs ↔ Shape ops bands k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Shape, Shape, ih]; rfl

theorem scaleFused_spec {k : Expansion.Linear.Level} (h : scaleFused? k xs a = some zs) :
    value ops zs = value ops xs * ops.val a ∧ zs.length ≤ 2 * xs.length ∧ Shape ops bands k zs := by
  unfold scaleFused? at h
  split at h <;> try contradiction
  obtain ⟨he, hl, hs⟩ := Expansion.Linear.scale_spec fused_sumExact fused_productExact fastExact h
  rw [fused_value, fused_value] at he
  exact ⟨he, hl, (fused_shape zs).mp hs⟩

end Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear
