module

public import Silmaril.Prelude.PossibleString.Basic

/-! # Windows and consistency

A `Window α` has an explicit start and length.  Its coordinates are the half-open
interval `start … start + length`, and each tuple coordinate carries a set of
possible values.  `StridedWindow` is a distinct source-coordinate representation
with `strideWindow` sampling `start + stride * i`.  A zero stride therefore repeats
one source coordinate, while each tuple coordinate still has its own independent
set of choices.  The empty window has no observations and is handled by the same
definitions.

`observe` accepts every window whose observed sets are contained in a point.
`marginal` collects values from all observed windows.  Singleton observations are
included by `observe`, which makes these operations an adjunction and gives the
usual extensive, monotone, idempotent closure on window sets.
-/

@[expose] public section

namespace Silmaril.PossibleString

universe u v

variable {α : Type u} {β : Type v}

/-- A set-valued tuple observed at an explicit start and length. -/
structure Window (α : Type u) where
  /-- First logical coordinate. -/
  start : Nat
  /-- Number of coordinates, possibly zero. -/
  length : Nat
  /-- Possible values at each tuple coordinate. -/
  values : Fin length → Set α

/-- The coordinate sampled by a window tuple index. -/
def Window.coord (w : Window α) (j : Fin w.length) : Nat := w.start + j.1

/-- A window with no coordinates. -/
def emptyWindow (start : Nat) : Window α := ⟨start, 0, Fin.elim0⟩

/-- The canonical singleton observation at one coordinate. -/
def singletonWindow (i : Nat) (x : α) : Window α :=
  ⟨i, 1, fun _ => {x}⟩

/-- A window whose tuple coordinates sample a source point with an explicit stride. -/
structure StridedWindow (α : Type u) where
  /-- First source coordinate. -/
  start : Nat
  /-- Distance between successive source coordinates. -/
  stride : Nat
  /-- Number of output coordinates, possibly zero. -/
  length : Nat
  /-- Possible values at each output coordinate. -/
  values : Fin length → Set α

/-- The source coordinate sampled by a strided window tuple index. -/
def StridedWindow.sourceCoord (w : StridedWindow α) (j : Fin w.length) : Nat :=
  w.start + w.stride * j.1

/-- A strided observation sampled from a point. -/
def strideWindow (p : Point α) (start stride length : Nat) : StridedWindow α :=
  ⟨start, stride, length, fun j => p (start + stride * j.1)⟩

/-- The contiguous output view of a strided window. -/
def StridedWindow.toWindow (w : StridedWindow α) : Window α :=
  ⟨w.start, w.length, w.values⟩

/-- A contiguous window sampled from a point. -/
def pointWindow (p : Point α) (start length : Nat) : Window α :=
  ⟨start, length, fun j => p (start + j.1)⟩

/-- The value sets of a window are contained in a point at their coordinates. -/
def Observes (p : Point α) (w : Window α) : Prop :=
  ∀ j, w.values j ⊆ p (w.coord j)

/-- The value sets of a strided window are contained in its source point. -/
def StridedObserves (p : Point α) (w : StridedWindow α) : Prop :=
  ∀ j, w.values j ⊆ p (w.sourceCoord j)

/-- All windows observed by a point, including empty and singleton observations. -/
def observe (p : Point α) : Set (Window α) := {w | Observes p w}

/-- The pointwise marginal obtained from every observed window. -/
def marginal (ws : Set (Window α)) : Point α := fun i =>
  {x | ∃ w ∈ ws, ∃ j : Fin w.length, w.coord j = i ∧ x ∈ w.values j}

/-- Saturate a family of windows by all windows allowed by its marginals. -/
def saturate (ws : Set (Window α)) : Set (Window α) := observe (marginal ws)

/-- A family of windows is consistent when it is closed under saturation. -/
def Consistent (ws : Set (Window α)) : Prop := saturate ws = ws

end Silmaril.PossibleString
