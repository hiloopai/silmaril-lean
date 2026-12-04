module

public import Silmaril.Prelude.PossibleString.Basic
public import Silmaril.Prelude.PossibleString.Union.Defs
import Silmaril.Proofs.Prelude.PossibleString.Union

/-! # Laws of partial union

`partialUnion` is defined exactly on compatible pairs (`partialUnion_defined_iff`) and
rejects any conflicting address (`partialUnion_eq_none_of_conflict`). Points with disjoint
supports are always compatible, and their raw union stays deterministic and finitely
supported. Union is commutative, has the empty point as identity, and is associative as a
partial operation (`partialUnion_assoc`). -/

@[expose] public section
namespace Silmaril.PossibleString

universe u

theorem compatible_comm {α : Type u} {p q : Point α} :
    compatible p q ↔ compatible q p :=
  Proofs.Prelude.PossibleString.Union.compatible_comm

theorem rawUnion_comm {α : Type u} (p q : Point α) : rawUnion p q = rawUnion q p :=
  Proofs.Prelude.PossibleString.Union.rawUnion_comm p q

theorem rawUnion_assoc {α : Type u} (p q r : Point α) :
    rawUnion (rawUnion p q) r = rawUnion p (rawUnion q r) :=
  Proofs.Prelude.PossibleString.Union.rawUnion_assoc p q r

theorem support_rawUnion {α : Type u} (p q : Point α) :
    support (rawUnion p q) = support p ∪ support q :=
  Proofs.Prelude.PossibleString.Union.support_rawUnion p q

/-- Disjoint supports never conflict. -/
theorem compatible_of_disjoint_support {α : Type u} {p q : Point α}
    (h : Disjoint (support p) (support q)) : compatible p q :=
  Proofs.Prelude.PossibleString.Union.compatible_of_disjoint_support h

theorem deterministic_rawUnion_of_compatible {α : Type u} {p q : Point α}
    (hp : Deterministic p) (hq : Deterministic q) (h : compatible p q) :
    Deterministic (rawUnion p q) :=
  Proofs.Prelude.PossibleString.Union.deterministic_rawUnion_of_compatible hp hq h

theorem finiteSupport_rawUnion {α : Type u} {p q : Point α} (hp : FiniteSupport p)
    (hq : FiniteSupport q) : FiniteSupport (rawUnion p q) :=
  Proofs.Prelude.PossibleString.Union.finiteSupport_rawUnion hp hq

theorem partialUnion_comm {α : Type u} (p q : DPoint α) :
    partialUnion p q = partialUnion q p :=
  Proofs.Prelude.PossibleString.Union.partialUnion_comm p q

theorem partialUnion_empty_left {α : Type u} (p : DPoint α) :
    partialUnion (emptyDPoint α) p = some p :=
  Proofs.Prelude.PossibleString.Union.partialUnion_empty_left p

theorem partialUnion_empty_right {α : Type u} (p : DPoint α) :
    partialUnion p (emptyDPoint α) = some p := by
  rw [partialUnion_comm, partialUnion_empty_left]

theorem partialUnion_defined_iff {α : Type u} (p q : DPoint α) :
    (partialUnion p q).isSome ↔ compatible p.point q.point :=
  Proofs.Prelude.PossibleString.Union.partialUnion_defined_iff p q

theorem partialUnion_eq_none_iff {α : Type u} (p q : DPoint α) :
    partialUnion p q = none ↔ ¬ compatible p.point q.point :=
  Proofs.Prelude.PossibleString.Union.partialUnion_eq_none_iff p q

/-- Two different possible values at one address reject the union. -/
theorem partialUnion_eq_none_of_conflict {α : Type u} {p q : DPoint α} {n : Nat} {x y : α}
    (hx : x ∈ p.point n) (hy : y ∈ q.point n) (hxy : x ≠ y) : partialUnion p q = none :=
  Proofs.Prelude.PossibleString.Union.partialUnion_eq_none_of_conflict hx hy hxy

theorem partialUnion_point {α : Type u} {p q : DPoint α} (h : compatible p.point q.point) :
    ∃ r, partialUnion p q = some r ∧ r.point = rawUnion p.point q.point :=
  Proofs.Prelude.PossibleString.Union.partialUnion_point h

/-- Points with disjoint supports always have a union, their raw union. -/
theorem partialUnion_of_disjoint_support {α : Type u} {p q : DPoint α}
    (h : Disjoint (support p.point) (support q.point)) :
    ∃ r, partialUnion p q = some r ∧ r.point = rawUnion p.point q.point :=
  partialUnion_point (compatible_of_disjoint_support h)

/-- Partial union is associative: both bracketings are defined together and agree. -/
theorem partialUnion_assoc {α : Type u} (p q r : DPoint α) :
    (partialUnion p q).bind (fun pq => partialUnion pq r) =
      (partialUnion q r).bind (fun qr => partialUnion p qr) :=
  Proofs.Prelude.PossibleString.Union.partialUnion_assoc p q r

theorem partialUnion_assoc_of_compatible {α : Type u} (p q r : DPoint α)
    (hpq : compatible p.point q.point) (hpr : compatible p.point r.point)
    (hqr : compatible q.point r.point) :
    ∃ left right, partialUnion (partialUnion p q |>.get (by simp [partialUnion, hpq])) r = some left ∧
      partialUnion p (partialUnion q r |>.get (by simp [partialUnion, hqr])) = some right ∧
      left.point = right.point :=
  Proofs.Prelude.PossibleString.Union.partialUnion_assoc_of_compatible p q r hpq hpr hqr

end Silmaril.PossibleString
