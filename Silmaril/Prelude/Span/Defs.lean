module

public import Init.Data.Int.Basic

/-! Half-open spans in natural coordinates. The length is always natural, including for spans
whose start is expressed as a signed displacement. Empty spans may sit on a boundary. -/

@[expose] public section

namespace Silmaril.Span

/-- The interval `[start, start + length)` in absolute coordinates. -/
structure Absolute where
  start : Nat
  length : Nat
  deriving DecidableEq, Repr

namespace Absolute

/-- The exclusive end of the span. -/
def stop (span : Absolute) : Nat := span.start + span.length

/-- Build a span from a start and exclusive end, rejecting reversed bounds. -/
def ofBounds (start stop : Nat) : Option Absolute :=
  if start ≤ stop then some ⟨start, stop - start⟩ else none

/-- The span lies in the coordinate space `[0, limit)`. An empty span at `limit` fits. -/
def Fits (span : Absolute) (limit : Nat) : Prop := span.stop ≤ limit

instance (span : Absolute) (limit : Nat) : Decidable (span.Fits limit) :=
  inferInstanceAs (Decidable (span.stop ≤ limit))

/-- Both boundaries of the child lie between the parent's boundaries. -/
def Within (child parent : Absolute) : Prop :=
  parent.start ≤ child.start ∧ child.stop ≤ parent.stop

instance (child parent : Absolute) : Decidable (child.Within parent) :=
  inferInstanceAs (Decidable (parent.start ≤ child.start ∧ child.stop ≤ parent.stop))

end Absolute

/-- A natural start offset from the parent's start, with a natural length. -/
structure Relative where
  offset : Nat
  length : Nat
  deriving DecidableEq, Repr

namespace Relative

def Fits (span : Relative) (parentLength : Nat) : Prop :=
  span.offset + span.length ≤ parentLength

instance (span : Relative) (parentLength : Nat) : Decidable (span.Fits parentLength) :=
  inferInstanceAs (Decidable (span.offset + span.length ≤ parentLength))

/-- Restore an absolute child when the relative span fits inside the parent. -/
def reconstruct (span : Relative) (parent : Absolute) : Option Absolute :=
  if span.Fits parent.length then some ⟨parent.start + span.offset, span.length⟩ else none

/-- Erase the absolute origin of a contained child. -/
def erase (parent child : Absolute) : Option Relative :=
  if child.Within parent then some ⟨child.start - parent.start, child.length⟩ else none

end Relative

/-- A signed displacement from the parent's start. Negative offsets place the start before
the parent's start. This coordinate type can describe spans outside the parent. -/
structure SignedRelative where
  offset : Int
  length : Nat
  deriving DecidableEq, Repr

namespace SignedRelative

/-- The restored start and exclusive end lie in the ambient coordinate space. -/
def Fits (span : SignedRelative) (parentStart limit : Nat) : Prop :=
  0 ≤ (parentStart : Int) + span.offset ∧
    (parentStart : Int) + span.offset + (span.length : Int) ≤ (limit : Int)

instance (span : SignedRelative) (parentStart limit : Nat) : Decidable (span.Fits parentStart limit) :=
  inferInstanceAs (Decidable
    (0 ≤ (parentStart : Int) + span.offset ∧
      (parentStart : Int) + span.offset + (span.length : Int) ≤ (limit : Int)))

/-- Restore an absolute span, rejecting a negative absolute start. Use `Fits` when the
ambient coordinate space also has an upper bound. -/
def reconstruct (span : SignedRelative) (parentStart : Nat) : Option Absolute :=
  let start := (parentStart : Int) + span.offset
  if 0 ≤ start then some ⟨start.toNat, span.length⟩ else none

/-- Erase the origin using signed subtraction, so starts before the origin are preserved. -/
def erase (parentStart : Nat) (child : Absolute) : SignedRelative :=
  ⟨(child.start : Int) - (parentStart : Int), child.length⟩

end SignedRelative

/-- The offset is added to the parent's exclusive end to obtain the child's **start**.
Zero starts at that end, a negative offset starts earlier, and a positive offset starts later. -/
structure EndRelative where
  offset : Int
  length : Nat
  deriving DecidableEq, Repr

namespace EndRelative

/-- The restored start and exclusive end lie in the ambient coordinate space. -/
def Fits (span : EndRelative) (parent : Absolute) (limit : Nat) : Prop :=
  SignedRelative.Fits ⟨span.offset, span.length⟩ parent.stop limit

instance (span : EndRelative) (parent : Absolute) (limit : Nat) : Decidable (span.Fits parent limit) :=
  inferInstanceAs (Decidable (SignedRelative.Fits ⟨span.offset, span.length⟩ parent.stop limit))

/-- Restore from the parent's exclusive end, rejecting a negative absolute start. -/
def reconstruct (span : EndRelative) (parent : Absolute) : Option Absolute :=
  SignedRelative.reconstruct ⟨span.offset, span.length⟩ parent.stop

/-- Erase the origin using the parent's exclusive end as the reference point. -/
def erase (parent child : Absolute) : EndRelative :=
  ⟨(child.start : Int) - (parent.stop : Int), child.length⟩

end EndRelative

end Silmaril.Span
