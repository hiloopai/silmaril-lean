module

public import Mathlib.Algebra.Order.Group.Defs
public import Std.Data.ExtHashMap

/-! Closed boxes and extensional R*Tree leaf queries over comparison-domain values. -/

@[expose] public section

namespace Silmaril.Machine.SQLite.Spatial.RTree

universe u v w

/-- An axis-aligned closed box. Use `Fin n` for an n-dimensional box. -/
structure Box (Axis : Type u) (Coord : Type v) [LE Coord] where
  lo : Axis → Coord
  hi : Axis → Coord
  ordered : ∀ i, lo i ≤ hi i

namespace Box

variable {Axis : Type u} {Coord : Type v} [LinearOrder Coord]

/-- The box consisting of a single point. -/
def point (p : Axis → Coord) : Box Axis Coord :=
  ⟨p, p, fun _ => le_rfl⟩

def HasPoint (box : Box Axis Coord) (p : Axis → Coord) : Prop :=
  ∀ i, box.lo i ≤ p i ∧ p i ≤ box.hi i

/-- Inclusive containment of the entire inner box. -/
def Contains (outer inner : Box Axis Coord) : Prop :=
  ∀ p, inner.HasPoint p → outer.HasPoint p

/-- The boxes share a point, possibly on their boundaries. -/
def Overlaps (a b : Box Axis Coord) : Prop :=
  ∃ p, a.HasPoint p ∧ b.HasPoint p

/-- At least one axis has zero width. -/
def Degenerate (box : Box Axis Coord) : Prop :=
  ∃ i, box.lo i = box.hi i

/-- Some axis has a strict gap between the two closed intervals. -/
def Separated (a b : Box Axis Coord) : Prop :=
  ∃ i, a.hi i < b.lo i ∨ b.hi i < a.lo i

variable [AddCommGroup Coord]

/-- Per-axis outward error budgets for the values actually compared. The lower
endpoint can move down by at most `lower i`, and the upper endpoint can move up
by at most `upper i`. Zero error is permitted on either endpoint. -/
def EndpointError (exact stored : Box Axis Coord) (lower upper : Axis → Coord) : Prop :=
  ∀ i, (exact.lo i - lower i ≤ stored.lo i ∧ stored.lo i ≤ exact.lo i) ∧
       (exact.hi i ≤ stored.hi i ∧ stored.hi i ≤ exact.hi i + upper i)

end Box

/-- The spatial relations supported by the inclusive endpoint-conjunction fragment. -/
inductive Query (Axis : Type u) (Coord : Type v) [LE Coord] where
  | point (p : Axis → Coord)
  | overlap (window : Box Axis Coord)
  | containedWithin (window : Box Axis Coord)

namespace Query

variable {Axis : Type u} {Coord : Type v} [LinearOrder Coord]

/-- The geometric interpretation on a box. -/
def Matches : Query Axis Coord → Box Axis Coord → Prop
  | .point p, box => box.HasPoint p
  | .overlap window, box => box.Overlaps window
  | .containedWithin window, box => window.Contains box

/-- SQL leaf predicates with the stored row endpoint on the left of each
comparison. Parameters and stored endpoints are already in the common
comparison domain. The conjunction spans all axes. -/
def SqlMatches : Query Axis Coord → Box Axis Coord → Prop
  | .point p, box => ∀ i, box.lo i ≤ p i ∧ box.hi i ≥ p i
  | .overlap window, box => ∀ i, box.lo i ≤ window.hi i ∧ box.hi i ≥ window.lo i
  | .containedWithin window, box => ∀ i, box.lo i ≥ window.lo i ∧ box.hi i ≤ window.hi i

end Query

/-- A finite snapshot keyed by row identity. SQLite row identities use `Int64`. -/
abbrev Store (Id : Type w) (Axis : Type u) (Coord : Type v)
    [BEq Id] [Hashable Id] [LE Coord] :=
  Std.ExtHashMap Id (Box Axis Coord)

namespace Store

variable {Id : Type w} {Axis : Type u} {Coord : Type v}
  [BEq Id] [Hashable Id] [LawfulBEq Id] [LinearOrder Coord]

/-- The result is a set of row identities, independent of traversal order. -/
def results (store : Store Id Axis Coord) (predicate : Box Axis Coord → Prop) (id : Id) : Prop :=
  ∃ box, store[id]? = some box ∧ predicate box

def query (store : Store Id Axis Coord) (q : Query Axis Coord) : Id → Prop :=
  store.results q.SqlMatches

/-- The stores have the same identities and paired boxes satisfy `rel`. -/
def Related (exact stored : Store Id Axis Coord) (rel : Box Axis Coord → Box Axis Coord → Prop) :
    Prop :=
  ∀ id : Id, match exact[id]?, stored[id]? with
    | none, none => True
    | some a, some b => rel a b
    | _, _ => False

/-- Every stored row encloses its corresponding exact row, with identical identities. -/
def Encloses (exact stored : Store Id Axis Coord) : Prop :=
  exact.Related stored fun a b => b.Contains a

end Store

namespace I32

variable {n : Nat}

/-- The signed-32 input domain of the exact integer profile. -/
def InRange (box : Box (Fin n) Int) : Prop :=
  ∀ i, Int32.minValue.toInt ≤ box.lo i ∧ box.hi i ≤ Int32.maxValue.toInt

instance (box : Box (Fin n) Int) : Decidable (InRange box) :=
  inferInstanceAs (Decidable (∀ i, Int32.minValue.toInt ≤ box.lo i ∧
    box.hi i ≤ Int32.maxValue.toInt))

/-- The two arrays of signed-32 coordinates, with ordering stated on their integer values. -/
structure StoredBox (n : Nat) where
  lo : Fin n → Int32
  hi : Fin n → Int32
  ordered : ∀ i, (lo i).toInt ≤ (hi i).toInt

/-- View the stored words in the exact integer comparison model. -/
def StoredBox.observe (box : StoredBox n) : Box (Fin n) Int :=
  ⟨fun i => (box.lo i).toInt, fun i => (box.hi i).toInt, box.ordered⟩

/-- Check the exact profile's domain and encode its ordered endpoints. -/
def encode (box : Box (Fin n) Int) : Option (StoredBox n) :=
  if h : InRange box then
    some {
      lo := fun i => Int32.ofIntLE (box.lo i) (h i).1 (le_trans (box.ordered i) (h i).2)
      hi := fun i => Int32.ofIntLE (box.hi i) (le_trans (h i).1 (box.ordered i)) (h i).2
      ordered := by intro i; simpa using box.ordered i }
  else none

end I32

end Silmaril.Machine.SQLite.Spatial.RTree
