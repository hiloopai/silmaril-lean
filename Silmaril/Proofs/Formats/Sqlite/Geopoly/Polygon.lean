module

public import Silmaril.Formats.Sqlite.Geopoly.Polygon.Defs
import Silmaril.Formats.Sqlite.Geopoly.Thms
import Silmaril.Proofs.Formats.Sqlite.Geopoly.Triangle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Formats.Sqlite.Geopoly

open Silmaril.Formats.Sqlite.Geopoly

variable {n m : Nat}

private theorem coordinate_mem (r : Ring n) (f : Point → ℝ) (i : Fin (n + 3)) :
    f (r.vertex i) ∈ r.coordinateValues f :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem vertex_in_bbox (r : Ring n) (i : Fin (n + 3)) : r.bbox.contains (r.vertex i) := by
  have hx := coordinate_mem r Prod.fst i
  have hy := coordinate_mem r Prod.snd i
  exact ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx,
    Finset.min'_le _ _ hy, Finset.le_max' _ _ hy⟩

theorem hull_in_bbox (r : Ring n) {p : Point} (hp : p ∈ r.hull) : r.bbox.contains p := by
  let box := Set.Icc r.bbox.minX r.bbox.maxX ×ˢ Set.Icc r.bbox.minY r.bbox.maxY
  have convexBox : Convex ℝ box :=
    (convex_Icc r.bbox.minX r.bbox.maxX).prod (convex_Icc r.bbox.minY r.bbox.maxY)
  have hvertices : Set.range r.vertex ⊆ box := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨xl, xh, yl, yh⟩ := vertex_in_bbox r i
    exact ⟨⟨xl, xh⟩, ⟨yl, yh⟩⟩
  obtain ⟨⟨xl, xh⟩, ⟨yl, yh⟩⟩ := convexHull_min hvertices convexBox hp
  exact ⟨xl, xh, yl, yh⟩

theorem vertex_mem_support (p : SimplePolygon n) (i : Fin (n + 3)) :
    p.ring.vertex i ∈ p.support := by
  have h : p.ring.vertex i ∈ p.ring.trace :=
    Set.mem_iUnion.2 ⟨i, ⟨0, le_rfl, zero_le_one, by simp⟩⟩
  rw [← p.frontier_eq_trace] at h
  exact p.support_closed.frontier_subset h

theorem polygon_bbox_minimal (p : SimplePolygon n) (box : Bounds)
    (h : ∀ ⦃q⦄, q ∈ p.support → box.contains q) : p.bbox.enclosedBy box := by
  have coordinate_bound (f : Point → ℝ) {lo hi : ℝ}
      (h : ∀ i, lo ≤ f (p.ring.vertex i) ∧ f (p.ring.vertex i) ≤ hi) :
      lo ≤ (p.ring.coordinateValues f).min' (p.ring.coordinateValues_nonempty f) ∧
      (p.ring.coordinateValues f).max' (p.ring.coordinateValues_nonempty f) ≤ hi := by
    constructor
    · apply Finset.le_min'
      intro _ hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact (h i).1
    · apply Finset.max'_le
      intro _ hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact (h i).2
  have hx := coordinate_bound Prod.fst (fun i => ⟨(h (vertex_mem_support p i)).1, (h (vertex_mem_support p i)).2.1⟩)
  have hy := coordinate_bound Prod.snd (fun i => (h (vertex_mem_support p i)).2.2)
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

theorem polygon_intersects_bbox {p : SimplePolygon n} {q : SimplePolygon m}
    (h : p.intersects q) : p.bbox.intersects q.bbox := by
  obtain ⟨x, hp, hq⟩ := h
  obtain ⟨pxl, pxh, pyl, pyh⟩ := hull_in_bbox p.ring (p.support_subset_hull hp)
  obtain ⟨qxl, qxh, qyl, qyh⟩ := hull_in_bbox q.ring (q.support_subset_hull hq)
  exact ⟨pxl.trans qxh, qxl.trans pxh, pyl.trans qyh, qyl.trans pyh⟩

theorem polygon_positiveOverlap_bbox {p : SimplePolygon n} {q : SimplePolygon m}
    (h : p.positiveOverlap q) : p.bbox.overlaps q.bbox := by
  have inBox {k : Nat} (r : SimplePolygon k) {x : Point} (hx : x ∈ r.interior) :
      r.bbox.containsInterior x :=
    Bounds.containsInterior_of_isOpen isOpen_interior
      (fun {_} hy => hull_in_bbox r.ring (r.support_subset_hull (interior_subset hy))) hx
  obtain ⟨x, hp, hq⟩ := h
  obtain ⟨pxl, pxh, pyl, pyh⟩ := inBox p hp
  obtain ⟨qxl, qxh, qyl, qyh⟩ := inBox q hq
  exact ⟨pxl.trans qxh, qxl.trans pxh, pyl.trans qyh, qyl.trans pyh⟩

private theorem segment_start (a b : Point) : a ∈ segment a b :=
  ⟨0, le_rfl, zero_le_one, by simp⟩

private theorem segment_stop (a b : Point) : b ∈ segment a b :=
  ⟨1, zero_le_one, le_rfl, by apply Prod.ext <;> dsimp <;> ring⟩

private theorem segment_comm (a b : Point) : segment a b = segment b a := by
  have swap (x y : Point) : segment x y ⊆ segment y x := by
    rintro _ ⟨u, hlo, hhi, rfl⟩
    refine ⟨1 - u, by linarith, by linarith, ?_⟩
    apply Prod.ext <;> dsimp <;> ring
  exact Set.Subset.antisymm (swap a b) (swap b a)

private theorem ab_zero (t : Triangle) {p : Point} (h : p ∈ segment t.a t.b) :
    t.weightC p = 0 := by
  obtain ⟨u, _, _, rfl⟩ := h
  simpa [Triangle.affine] using (t.weights_affine u 0).2

private theorem ac_zero (t : Triangle) {p : Point} (h : p ∈ segment t.a t.c) :
    t.weightB p = 0 := by
  obtain ⟨v, _, _, rfl⟩ := h
  simpa [Triangle.affine] using (t.weights_affine 0 v).1

private theorem bc_sum (t : Triangle) {p : Point} (h : p ∈ segment t.b t.c) :
    t.weightB p + t.weightC p = 1 := by
  obtain ⟨v, _, _, rfl⟩ := h
  have heq : (t.b.1 + v * (t.c.1 - t.b.1), t.b.2 + v * (t.c.2 - t.b.2)) =
      t.affine (1 - v) v := by
    apply Prod.ext <;> dsimp [Triangle.affine] <;> ring
  rw [heq, (t.weights_affine (1 - v) v).1, (t.weights_affine (1 - v) v).2]
  ring

private theorem ab_inter_ac (t : Triangle) :
    segment t.a t.b ∩ segment t.a t.c = {t.a} := by
  ext p
  constructor
  · rintro ⟨hab, hac⟩
    have h := t.affine_weights p
    rw [ab_zero t hab, ac_zero t hac] at h
    exact (show t.affine 0 0 = t.a by simp [Triangle.affine]) ▸ h.symm
  · rintro (rfl : p = t.a)
    exact ⟨segment_start _ _, segment_start _ _⟩

private theorem ab_inter_bc (t : Triangle) :
    segment t.a t.b ∩ segment t.b t.c = {t.b} := by
  ext p
  constructor
  · rintro ⟨hab, hbc⟩
    have h := t.affine_weights p
    have hv := ab_zero t hab
    have hu : t.weightB p = 1 := by simpa [hv] using bc_sum t hbc
    rw [hu, hv] at h
    exact h.symm.trans (by apply Prod.ext <;> dsimp [Triangle.affine] <;> ring)
  · rintro (rfl : p = t.b)
    exact ⟨segment_stop _ _, segment_start _ _⟩

private theorem bc_inter_ac (t : Triangle) :
    segment t.b t.c ∩ segment t.a t.c = {t.c} := by
  ext p
  constructor
  · rintro ⟨hbc, hac⟩
    have h := t.affine_weights p
    have hu := ac_zero t hac
    have hv : t.weightC p = 1 := by simpa [hu] using bc_sum t hbc
    rw [hu, hv] at h
    exact h.symm.trans (by apply Prod.ext <;> dsimp [Triangle.affine] <;> ring)
  · rintro (rfl : p = t.c)
    exact ⟨segment_stop _ _, segment_stop _ _⟩

private theorem edge_0 (t : Triangle) : t.toRing.edge 0 = segment t.a t.b := rfl
private theorem edge_1 (t : Triangle) : t.toRing.edge 1 = segment t.b t.c := rfl
private theorem edge_2 (t : Triangle) : t.toRing.edge 2 = segment t.a t.c :=
  segment_comm _ _

theorem triangle_ring_simple (t : Triangle) : t.toRing.IsSimple := by
  have hab : t.a ≠ t.b := by
    intro h
    apply t.noncollinear
    simp [determinant, h]
  have hac : t.a ≠ t.c := by
    intro h
    apply t.noncollinear
    simp [determinant, h]
  have hbc : t.b ≠ t.c := by
    intro h
    apply t.noncollinear
    simp [determinant, h, mul_comm]
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Triangle.toRing, Ne.symm hab,
      Ne.symm hac, Ne.symm hbc]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals simp only [Fin.reduceFinMk]
    all_goals
      first
      | rw [edge_0, edge_1, ab_inter_bc]
      | rw [edge_0, edge_2, ab_inter_ac]
      | rw [edge_1, edge_2, bc_inter_ac]
      | rw [Set.inter_comm, edge_0, edge_1, ab_inter_bc]
      | rw [Set.inter_comm, edge_0, edge_2, ab_inter_ac]
      | rw [Set.inter_comm, edge_1, edge_2, bc_inter_ac]
    all_goals
      ext p
      simp only [Ring.endpoints, Ring.next, Triangle.toRing, Fin.reduceAdd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Set.mem_inter_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      aesop

theorem triangle_frontier_eq_trace (t : Triangle) : frontier t.support = t.toRing.trace := by
  rw [← t.boundary_eq_frontier, t.boundary_eq_segments]
  ext p
  simp only [Ring.trace, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ((hab | hac) | hbc)
    · exact ⟨0, edge_0 t ▸ hab⟩
    · exact ⟨2, edge_2 t ▸ hac⟩
    · exact ⟨1, edge_1 t ▸ hbc⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl (edge_0 t ▸ hi))
    · exact Or.inr (edge_1 t ▸ hi)
    · exact Or.inl (Or.inr (edge_2 t ▸ hi))

theorem triangle_support_subset_hull (t : Triangle) : t.support ⊆ t.toRing.hull := by
  intro p hp
  obtain ⟨hu, hv, huv⟩ := hp
  let u := t.weightB p
  let v := t.weightC p
  let weight : Fin 3 → ℝ := ![1 - u - v, u, v]
  have hnonneg : ∀ i : Fin 3, 0 ≤ weight i := by
    intro i
    fin_cases i
    · change 0 ≤ 1 - u - v
      linarith
    · exact hu
    · exact hv
  have hsum : ∑ i, weight i = 1 := by
    rw [Fin.sum_univ_three]
    change 1 - u - v + u + v = 1
    ring
  have hmem := (convex_convexHull ℝ (Set.range t.toRing.vertex)).sum_mem
    (t := Finset.univ) (w := weight) (z := t.toRing.vertex)
    (fun i _ => hnonneg i) hsum (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  rw [Fin.sum_univ_three] at hmem
  have hpoint : weight 0 • t.toRing.vertex 0 + weight 1 • t.toRing.vertex 1 +
      weight 2 • t.toRing.vertex 2 = p := by
    rw [← t.affine_weights p]
    change (1 - u - v) • t.a + u • t.b + v • t.c = t.affine u v
    apply Prod.ext <;> dsimp [Triangle.affine] <;> ring
  exact hpoint ▸ hmem

theorem triangle_interior_nonempty (t : Triangle) : (_root_.interior t.support).Nonempty := by
  rw [← t.interior_eq_interior_support]
  refine ⟨t.affine (1 / 3) (1 / 3), ?_⟩
  change 0 < t.weightB _ ∧ 0 < t.weightC _ ∧ t.weightB _ + t.weightC _ < 1
  rw [(t.weights_affine (1 / 3) (1 / 3)).1, (t.weights_affine (1 / 3) (1 / 3)).2]
  norm_num

end Silmaril.Proofs.Formats.Sqlite.Geopoly
