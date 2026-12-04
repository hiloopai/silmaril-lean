module

public import Silmaril.Prelude.PossibleString.Union.Defs

public section

namespace Silmaril.Proofs.Prelude.PossibleString.Union

universe u

open Silmaril.PossibleString

variable {α : Type u}

theorem compatible_comm {p q : Point α} : compatible p q ↔ compatible q p :=
  ⟨fun h n _ _ hx hy => (h n hy hx).symm, fun h n _ _ hx hy => (h n hy hx).symm⟩

theorem rawUnion_comm (p q : Point α) : rawUnion p q = rawUnion q p := by
  funext n
  ext x
  simp [rawUnion, or_comm]

theorem rawUnion_assoc (p q r : Point α) :
    rawUnion (rawUnion p q) r = rawUnion p (rawUnion q r) := by
  funext n
  ext x
  simp [rawUnion, or_assoc]

theorem support_rawUnion (p q : Point α) : support (rawUnion p q) = support p ∪ support q := by
  ext n
  simp [support, rawUnion, Set.union_nonempty]

theorem compatible_of_disjoint_support {p q : Point α}
    (h : Disjoint (support p) (support q)) : compatible p q := by
  intro n x y hx hy
  exact (Set.disjoint_left.mp h (show n ∈ support p from ⟨x, hx⟩)
    (show n ∈ support q from ⟨y, hy⟩)).elim

theorem deterministic_rawUnion_of_compatible {p q : Point α} (hp : Deterministic p)
    (hq : Deterministic q) (h : compatible p q) : Deterministic (rawUnion p q) := by
  intro n x hx y hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hp n hx hy
  · exact h n hx hy
  · exact (h n hy hx).symm
  · exact hq n hx hy

theorem finiteSupport_rawUnion {p q : Point α} (hp : FiniteSupport p) (hq : FiniteSupport q) :
    FiniteSupport (rawUnion p q) := by
  rw [FiniteSupport, support_rawUnion]
  exact hp.union hq

private theorem dpoint_eq {p q : DPoint α} (h : p.point = q.point) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem partialUnion_defined_iff (p q : DPoint α) :
    (partialUnion p q).isSome ↔ compatible p.point q.point := by
  simp [partialUnion]

theorem partialUnion_eq_none_iff (p q : DPoint α) :
    partialUnion p q = none ↔ ¬ compatible p.point q.point := by
  simp [partialUnion]

private theorem partialUnion_eq_some_iff {p q r : DPoint α} :
    partialUnion p q = some r ↔ compatible p.point q.point ∧ r.point = rawUnion p.point q.point := by
  by_cases h : compatible p.point q.point
  · simp only [partialUnion, h, ↓reduceDIte, Option.some.injEq, true_and]
    exact ⟨fun hr => hr ▸ rfl, fun hr => dpoint_eq hr.symm⟩
  · simp [partialUnion, h]

theorem partialUnion_point {p q : DPoint α} (h : compatible p.point q.point) :
    ∃ r, partialUnion p q = some r ∧ r.point = rawUnion p.point q.point := by
  refine ⟨⟨rawUnion p.point q.point, deterministic_rawUnion_of_compatible p.deterministic
    q.deterministic h, finiteSupport_rawUnion p.finiteSupport q.finiteSupport⟩, ?_, rfl⟩
  exact partialUnion_eq_some_iff.mpr ⟨h, rfl⟩

theorem partialUnion_eq_none_of_conflict {p q : DPoint α} {n : Nat} {x y : α}
    (hx : x ∈ p.point n) (hy : y ∈ q.point n) (hxy : x ≠ y) : partialUnion p q = none :=
  (partialUnion_eq_none_iff p q).mpr fun h => hxy (h n hx hy)

theorem partialUnion_comm (p q : DPoint α) : partialUnion p q = partialUnion q p := by
  apply Option.ext
  intro r
  simp only [partialUnion_eq_some_iff, rawUnion_comm q.point]
  exact and_congr_left fun _ => compatible_comm

theorem partialUnion_empty_left (p : DPoint α) : partialUnion (emptyDPoint α) p = some p := by
  refine partialUnion_eq_some_iff.mpr ⟨fun n x y hx _ => by simp [emptyDPoint, empty] at hx, ?_⟩
  funext n
  ext x
  simp [rawUnion, emptyDPoint, empty]

private theorem compatible_rawUnion_left {p q r : Point α} :
    compatible (rawUnion p q) r ↔ compatible p r ∧ compatible q r :=
  ⟨fun h => ⟨fun n _ _ hx hy => h n (Or.inl hx) hy, fun n _ _ hx hy => h n (Or.inr hx) hy⟩,
    fun h n _ _ hx hy => hx.elim (fun hx => h.1 n hx hy) (fun hx => h.2 n hx hy)⟩

private theorem compatible_rawUnion_right {p q r : Point α} :
    compatible p (rawUnion q r) ↔ compatible p q ∧ compatible p r := by
  rw [compatible_comm, compatible_rawUnion_left, compatible_comm (p := q), compatible_comm (p := r)]

/-- The union of three points is defined exactly when they are pairwise compatible, and is
then their raw union. -/
private theorem union3_eq_some_iff (p q r s : DPoint α) :
    (partialUnion p q).bind (fun pq => partialUnion pq r) = some s ↔
      (compatible p.point q.point ∧ compatible p.point r.point ∧ compatible q.point r.point) ∧
        s.point = rawUnion (rawUnion p.point q.point) r.point := by
  simp only [Option.bind_eq_some_iff, partialUnion_eq_some_iff]
  constructor
  · rintro ⟨pq, ⟨hpq, hpqp⟩, hc, hs⟩
    rw [hpqp, compatible_rawUnion_left] at hc
    exact ⟨⟨hpq, hc⟩, hs.trans (by rw [hpqp])⟩
  · rintro ⟨⟨hpq, hpr, hqr⟩, hs⟩
    obtain ⟨pq, hpqEq, hpqp⟩ := partialUnion_point hpq
    refine ⟨pq, partialUnion_eq_some_iff.mp hpqEq, ?_, by rw [hs, hpqp]⟩
    rw [hpqp, compatible_rawUnion_left]
    exact ⟨hpr, hqr⟩

theorem partialUnion_assoc (p q r : DPoint α) :
    (partialUnion p q).bind (fun pq => partialUnion pq r) =
      (partialUnion q r).bind (fun qr => partialUnion p qr) := by
  apply Option.ext
  intro s
  rw [union3_eq_some_iff]
  simp only [Option.bind_eq_some_iff, partialUnion_eq_some_iff]
  constructor
  · rintro ⟨⟨hpq, hpr, hqr⟩, hs⟩
    obtain ⟨qr, hqrEq, hqrp⟩ := partialUnion_point hqr
    refine ⟨qr, partialUnion_eq_some_iff.mp hqrEq, ?_, by rw [hs, hqrp, rawUnion_assoc]⟩
    rw [hqrp, compatible_rawUnion_right]
    exact ⟨hpq, hpr⟩
  · rintro ⟨qr, ⟨hqr, hqrp⟩, hc, hs⟩
    rw [hqrp, compatible_rawUnion_right] at hc
    exact ⟨⟨hc.1, hc.2, hqr⟩, by rw [hs, hqrp, rawUnion_assoc]⟩

theorem partialUnion_assoc_of_compatible (p q r : DPoint α)
    (hpq : compatible p.point q.point) (hpr : compatible p.point r.point)
    (hqr : compatible q.point r.point) :
    ∃ left right, partialUnion (partialUnion p q |>.get (by simp [partialUnion, hpq])) r = some left ∧
      partialUnion p (partialUnion q r |>.get (by simp [partialUnion, hqr])) = some right ∧
      left.point = right.point := by
  obtain ⟨pq, hpqEq, hpqp⟩ := partialUnion_point hpq
  obtain ⟨qr, hqrEq, hqrp⟩ := partialUnion_point hqr
  have hl : compatible pq.point r.point := by rw [hpqp, compatible_rawUnion_left]; exact ⟨hpr, hqr⟩
  have hr : compatible p.point qr.point := by rw [hqrp, compatible_rawUnion_right]; exact ⟨hpq, hpr⟩
  obtain ⟨left, hleft, hleftp⟩ := partialUnion_point hl
  obtain ⟨right, hright, hrightp⟩ := partialUnion_point hr
  refine ⟨left, right, by simpa [hpqEq] using hleft, by simpa [hqrEq] using hright, ?_⟩
  rw [hleftp, hrightp, hpqp, hqrp, rawUnion_assoc]

end Silmaril.Proofs.Prelude.PossibleString.Union
