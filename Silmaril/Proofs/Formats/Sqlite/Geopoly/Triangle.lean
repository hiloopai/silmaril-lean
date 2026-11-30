module

public import Silmaril.Formats.Sqlite.Geopoly.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Instances.Real.Lemmas

public section

namespace Silmaril.Proofs.Formats.Sqlite.Geopoly

open Silmaril.Formats.Sqlite.Geopoly

theorem weights_affine (t : Triangle) (u v : ℝ) :
    t.weightB (t.affine u v) = u ∧ t.weightC (t.affine u v) = v := by
  constructor <;>
    dsimp [Triangle.weightB, Triangle.weightC, Triangle.affine] <;>
    apply (div_eq_iff t.noncollinear).2 <;> unfold determinant <;> ring

theorem affine_weights (t : Triangle) (p : Point) :
    t.affine (t.weightB p) (t.weightC p) = p := by
  apply Prod.ext <;>
    dsimp [Triangle.affine, Triangle.weightB, Triangle.weightC] <;>
    field_simp [t.noncollinear] <;> unfold determinant <;> ring

theorem positive_area (t : Triangle) : 0 < t.area := by
  exact abs_pos.mpr (div_ne_zero t.noncollinear (by norm_num))

private theorem interior_subset_support (t : Triangle) : t.interior ⊆ t.support := by
  intro p ⟨hu, hv, huv⟩
  exact ⟨hu.le, hv.le, huv.le⟩

private theorem continuous_weights (t : Triangle) :
    Continuous t.weightB ∧ Continuous t.weightC := by
  constructor
  · unfold Triangle.weightB determinant
    fun_prop
  · unfold Triangle.weightC determinant
    fun_prop

private theorem interior_isOpen (t : Triangle) : IsOpen t.interior := by
  obtain ⟨hb, hc⟩ := continuous_weights t
  change IsOpen ({p | 0 < t.weightB p} ∩ ({p | 0 < t.weightC p} ∩
    {p | t.weightB p + t.weightC p < 1}))
  exact (isOpen_lt continuous_const hb).inter
    ((isOpen_lt continuous_const hc).inter (isOpen_lt (hb.add hc) continuous_const))

theorem isClosed_support (t : Triangle) : IsClosed t.support := by
  obtain ⟨hb, hc⟩ := continuous_weights t
  change IsClosed ({p | 0 ≤ t.weightB p} ∩ ({p | 0 ≤ t.weightC p} ∩
    {p | t.weightB p + t.weightC p ≤ 1}))
  exact (isClosed_le continuous_const hb).inter
    ((isClosed_le continuous_const hc).inter (isClosed_le (hb.add hc) continuous_const))

private theorem exists_lt_gt_of_mem_open {s : Set ℝ} {x : ℝ} (ho : IsOpen s) (h : x ∈ s) :
    (∃ lo ∈ s, lo < x) ∧ (∃ hi ∈ s, x < hi) := by
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds h)
  obtain ⟨lo, halo, hlox⟩ := exists_between ha
  obtain ⟨hi, hxhi, hihb⟩ := exists_between hb
  exact ⟨⟨lo, hs ⟨halo, hlox.trans hb⟩, hlox⟩, ⟨hi, hs ⟨ha.trans hxhi, hihb⟩, hxhi⟩⟩

theorem interior_eq_interior_support (t : Triangle) : t.interior = interior t.support := by
  apply Set.Subset.antisymm ((interior_isOpen t).subset_interior_iff.mpr (interior_subset_support t))
  intro p hp
  let chart : Point → Point := fun q => t.affine q.1 q.2
  have hchart : Continuous chart := by
    unfold chart Triangle.affine
    fun_prop
  have hmem : (t.weightB p, t.weightC p) ∈ chart ⁻¹' interior t.support := by
    change t.affine (t.weightB p) (t.weightC p) ∈ interior t.support
    rwa [affine_weights]
  obtain ⟨xs, ys, hxs, hys, hu, hv, hrect⟩ :=
    isOpen_prod_iff.mp (isOpen_interior.preimage hchart) _ _ hmem
  obtain ⟨⟨ulo, hulo, hltu⟩, ⟨uhi, huhi, hgtu⟩⟩ := exists_lt_gt_of_mem_open hxs hu
  obtain ⟨⟨vlo, hvlo, hltv⟩, _⟩ := exists_lt_gt_of_mem_open hys hv
  have bounds (u v : ℝ) (hu : u ∈ xs) (hv : v ∈ ys) :
      0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 := by
    have hq := hrect (show (u, v) ∈ xs ×ˢ ys from ⟨hu, hv⟩)
    have hs : t.affine u v ∈ t.support := interior_subset hq
    change 0 ≤ t.weightB _ ∧ 0 ≤ t.weightC _ ∧ t.weightB _ + t.weightC _ ≤ 1 at hs
    simpa only [(weights_affine t u v).1, (weights_affine t u v).2] using hs
  have hsum := (bounds uhi _ huhi hv).2.2
  exact ⟨(bounds ulo _ hulo hv).1.trans_lt hltu,
    (bounds _ vlo hu hvlo).2.1.trans_lt hltv, by linarith⟩

theorem boundary_eq_frontier (t : Triangle) : t.boundary = frontier t.support := by
  rw [frontier, (isClosed_support t).closure_eq, ← interior_eq_interior_support]
  rfl

private theorem affine_ab (t : Triangle) (u : ℝ) :
    t.affine u 0 = (t.a.1 + u * (t.b.1 - t.a.1), t.a.2 + u * (t.b.2 - t.a.2)) := by
  simp [Triangle.affine]

private theorem affine_ac (t : Triangle) (v : ℝ) :
    t.affine 0 v = (t.a.1 + v * (t.c.1 - t.a.1), t.a.2 + v * (t.c.2 - t.a.2)) := by
  simp [Triangle.affine]

private theorem affine_bc (t : Triangle) (v : ℝ) :
    t.affine (1 - v) v = (t.b.1 + v * (t.c.1 - t.b.1), t.b.2 + v * (t.c.2 - t.b.2)) := by
  apply Prod.ext <;> dsimp [Triangle.affine] <;> ring

theorem boundary_eq_segments (t : Triangle) :
    t.boundary = segment t.a t.b ∪ segment t.a t.c ∪ segment t.b t.c := by
  ext p
  change (p ∈ t.support ∧ p ∉ t.interior) ↔
    (p ∈ segment t.a t.b ∨ p ∈ segment t.a t.c) ∨ p ∈ segment t.b t.c
  constructor
  · rintro ⟨⟨hu, hv, huv⟩, hnot⟩
    have hpoint := affine_weights t p
    by_cases hzero : t.weightC p = 0
    · exact Or.inl (Or.inl ⟨t.weightB p, hu, by linarith, by
        rw [← affine_ab]
        rw [hzero] at hpoint
        exact hpoint.symm⟩)
    by_cases hzero' : t.weightB p = 0
    · exact Or.inl (Or.inr ⟨t.weightC p, hv, by linarith, by
        rw [← affine_ac]
        rw [hzero'] at hpoint
        exact hpoint.symm⟩)
    have hedge : t.weightB p = 1 - t.weightC p := by
      by_contra h
      exact hnot ⟨lt_of_le_of_ne hu (Ne.symm hzero'), lt_of_le_of_ne hv (Ne.symm hzero),
        lt_of_le_of_ne huv (by intro he; apply h; linarith)⟩
    exact Or.inr ⟨t.weightC p, hv, by linarith, by
      rw [← affine_bc]
      rw [hedge] at hpoint
      exact hpoint.symm⟩
  · rintro ((⟨u, hlo, hhi, rfl⟩ | ⟨v, hlo, hhi, rfl⟩) | ⟨v, hlo, hhi, rfl⟩)
    · rw [← affine_ab]
      change (_ ≤ _ ∧ _ ≤ _ ∧ _ + _ ≤ _) ∧ ¬ (_ < _ ∧ _ < _ ∧ _ + _ < _)
      rw [(weights_affine t u 0).1, (weights_affine t u 0).2]
      simp [hlo, hhi]
    · rw [← affine_ac]
      change (_ ≤ _ ∧ _ ≤ _ ∧ _ + _ ≤ _) ∧ ¬ (_ < _ ∧ _ < _ ∧ _ + _ < _)
      rw [(weights_affine t 0 v).1, (weights_affine t 0 v).2]
      simp [hlo, hhi]
    · rw [← affine_bc]
      change (_ ≤ _ ∧ _ ≤ _ ∧ _ + _ ≤ _) ∧ ¬ (_ < _ ∧ _ < _ ∧ _ + _ < _)
      rw [(weights_affine t (1 - v) v).1, (weights_affine t (1 - v) v).2]
      refine ⟨⟨by linarith, hlo, by linarith⟩, ?_⟩
      rintro ⟨_, _, h⟩
      linarith

private theorem vertices_mem_support (t : Triangle) :
    t.a ∈ t.support ∧ t.b ∈ t.support ∧ t.c ∈ t.support := by
  have mem (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
      t.affine u v ∈ t.support := by
    change 0 ≤ t.weightB _ ∧ 0 ≤ t.weightC _ ∧ t.weightB _ + t.weightC _ ≤ 1
    rw [(weights_affine t u v).1, (weights_affine t u v).2]
    exact ⟨hu, hv, huv⟩
  have ha : t.affine 0 0 = t.a := by simp [Triangle.affine]
  have hb : t.affine 1 0 = t.b := by apply Prod.ext <;> dsimp [Triangle.affine] <;> ring
  have hc : t.affine 0 1 = t.c := by apply Prod.ext <;> dsimp [Triangle.affine] <;> ring
  exact ⟨ha ▸ mem 0 0 (by norm_num) (by norm_num) (by norm_num),
    hb ▸ mem 1 0 (by norm_num) (by norm_num) (by norm_num),
    hc ▸ mem 0 1 (by norm_num) (by norm_num) (by norm_num)⟩

private theorem weighted_bounds (a b c u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1) :
    let q := a + u * (b - a) + v * (c - a)
    min a (min b c) ≤ q ∧ q ≤ max a (max b c) := by
  have hw : 0 ≤ 1 - u - v := by linarith
  constructor
  · have ha : min a (min b c) ≤ a := min_le_left ..
    have hb : min a (min b c) ≤ b := (min_le_right ..).trans (min_le_left ..)
    have hc : min a (min b c) ≤ c := (min_le_right ..).trans (min_le_right ..)
    nlinarith only [mul_nonneg hw (sub_nonneg.mpr ha), mul_nonneg hu (sub_nonneg.mpr hb),
      mul_nonneg hv (sub_nonneg.mpr hc)]
  · have ha : a ≤ max a (max b c) := le_max_left ..
    have hb : b ≤ max a (max b c) := (le_max_left ..).trans (le_max_right ..)
    have hc : c ≤ max a (max b c) := (le_max_right ..).trans (le_max_right ..)
    nlinarith only [mul_nonneg hw (sub_nonneg.mpr ha), mul_nonneg hu (sub_nonneg.mpr hb),
      mul_nonneg hv (sub_nonneg.mpr hc)]

theorem support_in_bbox (t : Triangle) {p : Point} (h : p ∈ t.support) :
    t.bbox.contains p := by
  rcases h with ⟨hu, hv, huv⟩
  have hx := weighted_bounds t.a.1 t.b.1 t.c.1 _ _ hu hv huv
  have hy := weighted_bounds t.a.2 t.b.2 t.c.2 _ _ hu hv huv
  rw [← affine_weights t p]
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

theorem containsInterior_of_isOpen {box : Bounds} {s : Set Point} (hs : IsOpen s)
    (hbox : ∀ ⦃p⦄, p ∈ s → box.contains p) {p : Point} (hp : p ∈ s) :
    box.containsInterior p := by
  obtain ⟨rx, ry, hx, hy, hpx, hpy, hrect⟩ := isOpen_prod_iff.mp hs p.1 p.2 hp
  obtain ⟨⟨xlo, hxin, hxl⟩, ⟨xhi, hxout, hxh⟩⟩ := exists_lt_gt_of_mem_open hx hpx
  obtain ⟨⟨ylo, hyin, hyl⟩, ⟨yhi, hyout, hyh⟩⟩ := exists_lt_gt_of_mem_open hy hpy
  have bound (q : Point) (hq : q ∈ rx ×ˢ ry) : box.contains q := hbox (hrect hq)
  exact ⟨((bound (xlo, p.2) ⟨hxin, hpy⟩).1).trans_lt hxl,
    hxh.trans_le (bound (xhi, p.2) ⟨hxout, hpy⟩).2.1,
    ((bound (p.1, ylo) ⟨hpx, hyin⟩).2.2.1).trans_lt hyl,
    hyh.trans_le (bound (p.1, yhi) ⟨hpx, hyout⟩).2.2.2⟩

theorem interior_in_bbox (t : Triangle) {p : Point} (h : p ∈ t.interior) :
    t.bbox.containsInterior p :=
  containsInterior_of_isOpen (interior_isOpen t)
    (fun {_} hp => support_in_bbox t (interior_subset_support t hp)) h

theorem intersects_bbox {a b : Triangle} (h : a.intersects b) :
    a.bbox.intersects b.bbox := by
  obtain ⟨p, ha, hb⟩ := h
  obtain ⟨axl, axh, ayl, ayh⟩ := support_in_bbox a ha
  obtain ⟨bxl, bxh, byl, byh⟩ := support_in_bbox b hb
  exact ⟨axl.trans bxh, bxl.trans axh, ayl.trans byh, byl.trans ayh⟩

theorem positiveOverlap_bbox {a b : Triangle} (h : a.positiveOverlap b) :
    a.bbox.overlaps b.bbox := by
  obtain ⟨p, ha, hb⟩ := h
  obtain ⟨axl, axh, ayl, ayh⟩ := interior_in_bbox a ha
  obtain ⟨bxl, bxh, byl, byh⟩ := interior_in_bbox b hb
  exact ⟨axl.trans bxh, bxl.trans axh, ayl.trans byh, byl.trans ayh⟩

theorem bbox_minimal {t : Triangle} {box : Bounds}
    (h : ∀ ⦃p⦄, p ∈ t.support → box.contains p) :
    t.bbox.enclosedBy box := by
  obtain ⟨ha, hb, hc⟩ := vertices_mem_support t
  obtain ⟨axl, axh, ayl, ayh⟩ := h ha
  obtain ⟨bxl, bxh, byl, byh⟩ := h hb
  obtain ⟨cxl, cxh, cyl, cyh⟩ := h hc
  exact ⟨le_min axl (le_min bxl cxl), max_le axh (max_le bxh cxh),
    le_min ayl (le_min byl cyl), max_le ayh (max_le byh cyh)⟩

private theorem signs_stable {a b : ℝ} (h : |b - a| < |a|) :
    (0 ≤ a ↔ 0 ≤ b) ∧ (0 < a ↔ 0 < b) := by
  have ⟨hlo, hhi⟩ := abs_lt.mp h
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha] at hlo hhi
    have hb : 0 < b := by linarith
    have ha' : 0 < a := by linarith
    exact ⟨iff_of_true ha hb.le, iff_of_true ha' hb⟩
  · rw [abs_of_neg ha] at hlo hhi
    have hb : b < 0 := by linarith
    exact ⟨iff_of_false ha.not_ge hb.not_ge, iff_of_false ha.le.not_gt hb.le.not_gt⟩

theorem classification_stable {a b : Triangle} {p q : Point}
    (ha : |b.weightA q - a.weightA p| < |a.weightA p|)
    (hb : |b.weightB q - a.weightB p| < |a.weightB p|)
    (hc : |b.weightC q - a.weightC p| < |a.weightC p|) :
    (p ∈ a.support ↔ q ∈ b.support) ∧ (p ∈ a.interior ↔ q ∈ b.interior) := by
  obtain ⟨hna, hpa⟩ := signs_stable ha
  obtain ⟨hnb, hpb⟩ := signs_stable hb
  obtain ⟨hnc, hpc⟩ := signs_stable hc
  simp only [Triangle.weightA, sub_nonneg, sub_pos] at hna hpa
  exact ⟨and_congr hnb (and_congr hnc hna), and_congr hpb (and_congr hpc hpa)⟩

end Silmaril.Proofs.Formats.Sqlite.Geopoly
