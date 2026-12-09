module

public import Init.Data.Int.Basic

/-! Half-open spans in natural coordinates. The length is always natural, including for spans
whose start is expressed as a signed displacement. Empty spans may sit on a boundary. -/

@[expose] public section

namespace Silmaril

/-- The interval `[start, start + length)`. The same structure is used for ambient and
parent-relative natural coordinates. -/
structure Span where
  start : Nat
  length : Nat
  deriving DecidableEq, Repr

namespace Span

/-- The exclusive end of the span. -/
def stop (span : Span) : Nat := span.start + span.length

/-- Build a span from a start and exclusive end, rejecting reversed bounds. -/
def ofBounds (start stop : Nat) : Option Span :=
  if start ≤ stop then some ⟨start, stop - start⟩ else none

/-- The span lies in the coordinate space `[0, limit)`. An empty span at `limit` fits. -/
def Fits (span : Span) (limit : Nat) : Prop := span.stop ≤ limit

instance (span : Span) (limit : Nat) : Decidable (span.Fits limit) :=
  inferInstanceAs (Decidable (span.stop ≤ limit))

/-- Both boundaries of the child lie between the parent's boundaries. -/
def Within (child parent : Span) : Prop :=
  parent.start ≤ child.start ∧ child.stop ≤ parent.stop

instance (child parent : Span) : Decidable (child.Within parent) :=
  inferInstanceAs (Decidable (parent.start ≤ child.start ∧ child.stop ≤ parent.stop))

/-- Restore a child from parent-relative natural coordinates when it fits. -/
def reconstruct (relative parent : Span) : Option Span :=
  if relative.Fits parent.length then
    some ⟨parent.start + relative.start, relative.length⟩
  else none

/-- Erase the parent's origin from a contained child. -/
def erase (parent child : Span) : Option Span :=
  if child.Within parent then some ⟨child.start - parent.start, child.length⟩ else none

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

/-- Restore a natural span, rejecting a negative absolute start. Use `Fits` when the
ambient coordinate space also has an upper bound. -/
def reconstruct (span : SignedRelative) (parentStart : Nat) : Option Span :=
  let start := (parentStart : Int) + span.offset
  if 0 ≤ start then some ⟨start.toNat, span.length⟩ else none

/-- Erase the origin using signed subtraction, so starts before the origin are preserved. -/
def erase (parentStart : Nat) (child : Span) : SignedRelative :=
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
def Fits (span : EndRelative) (parent : Span) (limit : Nat) : Prop :=
  SignedRelative.Fits ⟨span.offset, span.length⟩ parent.stop limit

instance (span : EndRelative) (parent : Span) (limit : Nat) : Decidable (span.Fits parent limit) :=
  inferInstanceAs (Decidable (SignedRelative.Fits ⟨span.offset, span.length⟩ parent.stop limit))

/-- Restore from the parent's exclusive end, rejecting a negative absolute start. -/
def reconstruct (span : EndRelative) (parent : Span) : Option Span :=
  SignedRelative.reconstruct ⟨span.offset, span.length⟩ parent.stop

/-- Erase the origin using the parent's exclusive end as the reference point. -/
def erase (parent child : Span) : EndRelative :=
  ⟨(child.start : Int) - (parent.stop : Int), child.length⟩

end EndRelative

end Span

end Silmaril
