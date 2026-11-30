module

public import Silmaril.Machine.SQLite.Spatial.RTree.Defs
import Silmaril.Proofs.Machine.SQLite.Spatial.RTree.Correctness

public section

namespace Silmaril.Machine.SQLite.Spatial.RTree

universe u v w

namespace Box

variable {Axis : Type u} {Coord : Type v} [LinearOrder Coord]

theorem contains_iff {outer inner : Box Axis Coord} :
    outer.Contains inner ↔ ∀ i, outer.lo i ≤ inner.lo i ∧ inner.hi i ≤ outer.hi i :=
  Proofs.Machine.SQLite.Spatial.RTree.contains_iff

theorem overlaps_iff {a b : Box Axis Coord} :
    a.Overlaps b ↔ ∀ i, a.lo i ≤ b.hi i ∧ b.lo i ≤ a.hi i :=
  Proofs.Machine.SQLite.Spatial.RTree.overlaps_iff

theorem separated_iff_not_overlaps {a b : Box Axis Coord} :
    a.Separated b ↔ ¬ a.Overlaps b :=
  Proofs.Machine.SQLite.Spatial.RTree.separated_iff_not_overlaps

@[simp] theorem hasPoint_point {p q : Axis → Coord} : (point p).HasPoint q ↔ q = p := by
  exact ⟨fun h => funext fun i => le_antisymm (h i).2 (h i).1,
    fun h i => h ▸ ⟨le_rfl, le_rfl⟩⟩

theorem point_degenerate [Nonempty Axis] (p : Axis → Coord) : (point p).Degenerate :=
  Nonempty.elim inferInstance fun i => ⟨i, rfl⟩

variable [AddCommGroup Coord]
variable {exact stored window : Box Axis Coord} {lower upper : Axis → Coord}

theorem EndpointError.contains (h : exact.EndpointError stored lower upper) :
    stored.Contains exact :=
  Proofs.Machine.SQLite.Spatial.RTree.contains_of_endpointError h

variable [IsOrderedAddMonoid Coord]

/-- A stored overlap can bridge a gap only up to the error of the endpoint facing that gap. -/
theorem EndpointError.overlap_bounds (h : exact.EndpointError stored lower upper)
    (hit : stored.Overlaps window) :
    ∀ i, exact.lo i ≤ window.hi i + lower i ∧ window.lo i ≤ exact.hi i + upper i :=
  Proofs.Machine.SQLite.Spatial.RTree.overlap_endpoint_bounds h hit

/-- A strict gap larger than the relevant endpoint error still rejects the stored row. -/
theorem EndpointError.not_overlaps_of_gap (h : exact.EndpointError stored lower upper)
    (gap : ∃ i, window.hi i + lower i < exact.lo i ∨ exact.hi i + upper i < window.lo i) :
    ¬ stored.Overlaps window :=
  Proofs.Machine.SQLite.Spatial.RTree.not_overlaps_of_gap h gap

/-- An exact row with enough clearance on both sides is still contained after storage. -/
theorem EndpointError.contains_of_margin (h : exact.EndpointError stored lower upper)
    (margin : ∀ i, window.lo i + lower i ≤ exact.lo i ∧ exact.hi i + upper i ≤ window.hi i) :
    window.Contains stored :=
  Proofs.Machine.SQLite.Spatial.RTree.contains_of_margin h margin

end Box

variable {Axis : Type u} {Coord : Type v} [LinearOrder Coord]

theorem Query.sqlMatches_iff (q : Query Axis Coord) (box : Box Axis Coord) :
    q.SqlMatches box ↔ q.Matches box :=
  Proofs.Machine.SQLite.Spatial.RTree.sqlMatches_iff q box

namespace Store

variable {Id : Type w} [BEq Id] [Hashable Id] [LawfulBEq Id]
variable {exact stored : Store Id Axis Coord}

theorem query_iff_results (store : Store Id Axis Coord) (q : Query Axis Coord) (id : Id) :
    store.query q id ↔ store.results q.Matches id :=
  Proofs.Machine.SQLite.Spatial.RTree.query_iff_results store q id

theorem query_iff_of_exact (h : exact.Related stored Eq) (q : Query Axis Coord) (id : Id) :
    stored.query q id ↔ exact.query q id :=
  Proofs.Machine.SQLite.Spatial.RTree.query_iff_of_exact h q id

/-- Storing enclosing boxes preserves point hits. -/
theorem point_of_encloses (h : exact.Encloses stored) (p : Axis → Coord) {id : Id}
    (hit : exact.query (.point p) id) : stored.query (.point p) id :=
  Proofs.Machine.SQLite.Spatial.RTree.point_of_encloses h p hit

/-- Storing enclosing boxes preserves overlap hits. -/
theorem overlap_of_encloses (h : exact.Encloses stored) (window : Box Axis Coord) {id : Id}
    (hit : exact.query (.overlap window) id) : stored.query (.overlap window) id :=
  Proofs.Machine.SQLite.Spatial.RTree.overlap_of_encloses h window hit

/-- A stored contained-within hit implies the corresponding exact hit. -/
theorem containedWithin_of_encloses (h : exact.Encloses stored) (window : Box Axis Coord)
    {id : Id} (hit : stored.query (.containedWithin window) id) :
    exact.query (.containedWithin window) id :=
  Proofs.Machine.SQLite.Spatial.RTree.containedWithin_of_encloses h window hit

end Store

namespace I32

theorem encode_iff {n : Nat} {box : Box (Fin n) Int} :
    (∃ out, encode box = some out) ↔ InRange box :=
  Proofs.Machine.SQLite.Spatial.RTree.encode_iff

@[simp] theorem observe_of_encode {n : Nat} {box : Box (Fin n) Int} {out : StoredBox n}
    (h : encode box = some out) : out.observe = box :=
  Proofs.Machine.SQLite.Spatial.RTree.observe_of_encode h

/-- The stored signed-32 coordinates give the exact geometric answer. -/
theorem sqlMatches_of_encode {n : Nat} {box : Box (Fin n) Int} {out : StoredBox n}
    (h : encode box = some out) (q : Query (Fin n) Int) :
    q.SqlMatches out.observe ↔ q.Matches box := by
  rw [observe_of_encode h, Query.sqlMatches_iff]

end I32

end Silmaril.Machine.SQLite.Spatial.RTree
