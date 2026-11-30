module

public import Silmaril.Machine.SQLite.Spatial.RTree.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic

public section

namespace Silmaril.Proofs.Machine.SQLite.Spatial.RTree

open Silmaril.Machine.SQLite.Spatial.RTree

universe u v w

variable {Axis : Type u} {Coord : Type v} [LinearOrder Coord]

theorem contains_iff {outer inner : Box Axis Coord} :
    outer.Contains inner ↔ ∀ i, outer.lo i ≤ inner.lo i ∧ inner.hi i ≤ outer.hi i := by
  constructor
  · intro h i
    exact ⟨(h inner.lo (fun j => ⟨le_rfl, inner.ordered j⟩) i).1,
      (h inner.hi (fun j => ⟨inner.ordered j, le_rfl⟩) i).2⟩
  · intro h p hp i
    exact ⟨le_trans (h i).1 (hp i).1, le_trans (hp i).2 (h i).2⟩

theorem overlaps_iff {a b : Box Axis Coord} :
    a.Overlaps b ↔ ∀ i, a.lo i ≤ b.hi i ∧ b.lo i ≤ a.hi i := by
  constructor
  · rintro ⟨p, ha, hb⟩ i
    exact ⟨le_trans (ha i).1 (hb i).2, le_trans (hb i).1 (ha i).2⟩
  · intro h
    exact ⟨fun i => max (a.lo i) (b.lo i),
      fun i => ⟨le_max_left .., max_le (a.ordered i) (h i).2⟩,
      fun i => ⟨le_max_right .., max_le (h i).1 (b.ordered i)⟩⟩

theorem separated_iff_not_overlaps {a b : Box Axis Coord} :
    a.Separated b ↔ ¬ a.Overlaps b := by
  classical
  simp only [Box.Separated, overlaps_iff, not_forall, not_and_or, not_le]
  exact exists_congr fun _ => or_comm

theorem sqlMatches_iff (q : Query Axis Coord) (box : Box Axis Coord) :
    q.SqlMatches box ↔ q.Matches box := by
  cases q with
  | point => rfl
  | overlap => exact overlaps_iff.symm
  | containedWithin => exact contains_iff.symm

section Error

variable [AddCommGroup Coord]
variable {exact stored window : Box Axis Coord} {lower upper : Axis → Coord}

theorem contains_of_endpointError (h : exact.EndpointError stored lower upper) :
    stored.Contains exact :=
  contains_iff.mpr fun i => ⟨(h i).1.2, (h i).2.1⟩

variable [IsOrderedAddMonoid Coord]

theorem overlap_endpoint_bounds (h : exact.EndpointError stored lower upper)
    (hit : stored.Overlaps window) :
    ∀ i, exact.lo i ≤ window.hi i + lower i ∧ window.lo i ≤ exact.hi i + upper i := by
  intro i
  obtain ⟨hlo, hhi⟩ := overlaps_iff.mp hit i
  exact ⟨sub_le_iff_le_add.mp (le_trans (h i).1.1 hlo), le_trans hhi (h i).2.2⟩

theorem not_overlaps_of_gap (h : exact.EndpointError stored lower upper)
    (gap : ∃ i, window.hi i + lower i < exact.lo i ∨ exact.hi i + upper i < window.lo i) :
    ¬ stored.Overlaps window := by
  rintro hit
  obtain ⟨i, left | right⟩ := gap
  · exact (not_lt_of_ge (overlap_endpoint_bounds h hit i).1) left
  · exact (not_lt_of_ge (overlap_endpoint_bounds h hit i).2) right

theorem contains_of_margin (h : exact.EndpointError stored lower upper)
    (margin : ∀ i, window.lo i + lower i ≤ exact.lo i ∧ exact.hi i + upper i ≤ window.hi i) :
    window.Contains stored := by
  apply contains_iff.mpr
  intro i
  exact ⟨le_trans (le_sub_iff_add_le.mpr (margin i).1) (h i).1.1,
    le_trans (h i).2.2 (margin i).2⟩

end Error

section Store

variable {Id : Type w} [BEq Id] [Hashable Id] [LawfulBEq Id]
variable {exact stored : Store Id Axis Coord}
variable {rel : Box Axis Coord → Box Axis Coord → Prop}

theorem related_symm (h : exact.Related stored rel) :
    stored.Related exact fun b a => rel a b := by
  intro id
  have pair := h id
  cases ha : exact[id]? <;> cases hb : stored[id]? <;> rw [ha, hb] at pair <;> exact pair

theorem results_of_related (h : exact.Related stored rel)
    {p q : Box Axis Coord → Prop} (transfer : ∀ a b, rel a b → p a → q b)
    {id : Id} (hit : exact.results p id) : stored.results q id := by
  obtain ⟨a, ha, hp⟩ := hit
  have pair := h id
  rw [ha] at pair
  cases hb : stored[id]? with
  | none =>
    rw [hb] at pair
    exact False.elim pair
  | some b =>
    rw [hb] at pair
    exact ⟨b, hb, transfer a b pair hp⟩

theorem query_iff_results (store : Store Id Axis Coord) (q : Query Axis Coord) (id : Id) :
    store.query q id ↔ store.results q.Matches id := by
  simp only [Store.query, Store.results, sqlMatches_iff]

theorem query_iff_of_exact (h : exact.Related stored Eq) (q : Query Axis Coord) (id : Id) :
    stored.query q id ↔ exact.query q id := by
  constructor
  · exact results_of_related (related_symm h) fun _ _ eq hit => eq ▸ hit
  · exact results_of_related h fun _ _ eq hit => eq ▸ hit

theorem point_of_encloses (h : exact.Encloses stored) (p : Axis → Coord) {id : Id}
    (hit : exact.query (.point p) id) : stored.query (.point p) id := by
  apply results_of_related h _ hit
  intro _ _ encloses hp
  exact encloses p hp

theorem overlap_of_encloses (h : exact.Encloses stored) (window : Box Axis Coord) {id : Id}
    (hit : exact.query (.overlap window) id) : stored.query (.overlap window) id := by
  apply results_of_related h _ hit
  intro a b encloses ha
  obtain ⟨p, hpa, hpw⟩ := (sqlMatches_iff (.overlap window) a).mp ha
  exact (sqlMatches_iff (.overlap window) b).mpr ⟨p, encloses p hpa, hpw⟩

theorem containedWithin_of_encloses (h : exact.Encloses stored) (window : Box Axis Coord)
    {id : Id} (hit : stored.query (.containedWithin window) id) :
    exact.query (.containedWithin window) id := by
  apply results_of_related (related_symm h) _ hit
  intro b a encloses hb
  exact (sqlMatches_iff (.containedWithin window) a).mpr fun p hp =>
    (sqlMatches_iff (.containedWithin window) b).mp hb p (encloses p hp)

end Store

theorem encode_iff {n : Nat} {box : Box (Fin n) Int} :
    (∃ out, I32.encode box = some out) ↔ I32.InRange box := by
  by_cases h : I32.InRange box <;> simp [I32.encode, h]

theorem observe_of_encode {n : Nat} {box : Box (Fin n) Int} {out : I32.StoredBox n}
    (h : I32.encode box = some out) : out.observe = box := by
  unfold I32.encode at h
  split at h
  · obtain ⟨rfl⟩ := h
    cases box
    simp [I32.StoredBox.observe]
  · contradiction

end Silmaril.Proofs.Machine.SQLite.Spatial.RTree
