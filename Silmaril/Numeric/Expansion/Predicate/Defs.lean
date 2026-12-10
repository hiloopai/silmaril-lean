module

public import Silmaril.Numeric.Expansion.Filter.Defs

/-! # Adaptive orientation of three packed binary points -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Predicate

open Silmaril.Numeric.Ieee754

structure Point (F : Std.Interchange) where
  x : Binary F
  y : Binary F
  deriving DecidableEq, Repr

variable {F : Std.Interchange}

abbrev Point.Finite (a : Point F) : Prop := Filter.Finite a.x ∧ Filter.Finite a.y

/-- Exact signed double area, defined on the decoded IEEE values. -/
def determinant (a b c : Point F) : ℚ :=
  (Filter.value a.x - Filter.value c.x) * (Filter.value b.y - Filter.value c.y) -
  (Filter.value a.y - Filter.value c.y) * (Filter.value b.x - Filter.value c.x)

/-- Positive means counterclockwise. Zero includes coincident points. -/
def orientation (a b c : Point F) : Ordering :=
  let v := determinant a b c
  if v < 0 then .lt else if 0 < v then .gt else .eq

/-- Units of the estimate. This rational is used only in the specification. -/
def areaUnit (a b c : Point F) : ℚ :=
  Filter.step F (Filter.axisShift a.x b.x c.x) * Filter.step F (Filter.axisShift a.y b.y c.y)

structure Estimate where
  center : ℤ
  radius : ℤ
  deriving DecidableEq, Repr

/-- Compute only with rounded coordinates. Each translated difference has error at most one. -/
@[inline] def estimate (a b c : Point F) : Estimate :=
  let x := Filter.axisShift a.x b.x c.x
  let y := Filter.axisShift a.y b.y c.y
  let cx := Filter.rounded c.x x
  let cy := Filter.rounded c.y y
  let ax := Filter.rounded a.x x - cx
  let ay := Filter.rounded a.y y - cy
  let bx := Filter.rounded b.x x - cx
  let by' := Filter.rounded b.y y - cy
  ⟨ax * by' - ay * bx, |ax| + |by'| + |ay| + |bx| + 2⟩

/-- Both endpoints are included. Touching zero is inconclusive. -/
def Estimate.sign? (e : Estimate) : Option Ordering :=
  if e.center < -e.radius then some .lt
  else if e.radius < e.center then some .gt
  else none

/-- Exact fallback in squared least-quantum units. -/
def gridDet (a b c : Point F) : ℤ :=
  let cx := Filter.index c.x
  let cy := Filter.index c.y
  (Filter.index a.x - cx) * (Filter.index b.y - cy) -
  (Filter.index a.y - cy) * (Filter.index b.x - cx)

def gridSign (a b c : Point F) : Ordering :=
  let v := gridDet a b c
  if v < 0 then .lt else if 0 < v then .gt else .eq

inductive Path where
  | filter
  | refinement
  | exact
  deriving DecidableEq, Repr

structure Answer where
  sign : Ordering
  path : Path
  deriving DecidableEq, Repr

/-- A partial sign decision, for example from a future packed expansion. -/
abbrev Refinement (F : Std.Interchange) := Point F → Point F → Point F → Option Ordering

def Sound (refine : Refinement F) : Prop :=
  ∀ a b c s, a.Finite → b.Finite → c.Finite → refine a b c = some s → s = orientation a b c

/-- Reject nonfinite inputs first. Call the refinement only on filter misses, then fall
back to the full integer grid if necessary. Each partial decision must be sound. -/
@[inline] def orient2dUsing (first refine : Refinement F) (a b c : Point F) : Option Answer :=
  if a.Finite ∧ b.Finite ∧ c.Finite then
    match first a b c with
    | some s => some ⟨s, .filter⟩
    | none =>
      match refine a b c with
      | some s => some ⟨s, .refinement⟩
      | none => some ⟨gridSign a b c, .exact⟩
  else none

/-- Adaptive orientation with the common-scale fixed-point filter. -/
def orient2dWith (refine : Refinement F) (a b c : Point F) : Option Answer :=
  orient2dUsing (fun p q r => (estimate p q r).sign?) refine a b c

/-- Two-stage orientation, with no hypotheses on the packed words. -/
def orient2d (a b c : Point F) : Option Answer :=
  orient2dWith (fun _ _ _ => none) a b c

end Silmaril.Numeric.Expansion.Predicate
