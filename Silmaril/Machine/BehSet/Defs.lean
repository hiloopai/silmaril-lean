module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.CompleteLattice.Lemmas

/-! # Behaviour sets: a complete lattice on raw trace predicates

A *behaviour set* is a set of finite event-list traces `Set (List Event)`.
The collection of all behaviour sets inherits the **complete lattice** on `Set`:

```
⊥  = ∅          (no behaviour ever)
⊤  = Set.univ   (every finite trace)
A ⊓ B = A ∩ B
A ⊔ B = A ∪ B
⊓ F = ⋂ F,  ⊔ F = ⋃ F
```

**Refinement direction.** `A ≤ B` (`A ⊆ B`) means every trace admitted by A
is also admitted by B. We read `A ≤ B` as *"A refines B"*: A is a stricter
implementation that can only produce what B already allows. In memory-model
terms, SC ≤ TSO because SC permits fewer executions.

**Law-restricted subclasses.** Not every element of the complete lattice
satisfies useful semantic laws. We name the two most common closed families:

* `PrefixClosed` — if `ts ++ ts'` is a trace, so is `ts`.
* `ExtensionClosed` — a liveness property: every trace has a one-step extension
  that is also a trace.

Closure theorems state which lattice operations preserve each law.
-/

@[expose] public section

namespace Silmaril.Machine.BehSet

universe v

variable {Event : Type v}

/-- A behaviour set is a set of finite event-list traces. The underlying type
`Set (List Event)` already carries the complete lattice structure from
`Mathlib.Order.CompleteLattice`. This alias makes it easy to reason about
refinement and lattice operations in one place. -/
abbrev BehSet (Event : Type v) : Type v := Set (List Event)

/-! ## The refinement order

`A ≤ B` is set inclusion `A ⊆ B`: A's traces are a subset of B's traces.
Read: *A is a refinement of B* (A is at least as restrictive). -/

section Order

variable (A B : BehSet Event)

/-- `A refines B`: every A-trace is a B-trace (A is more restrictive). -/
abbrev Refines : Prop := A ⊆ B

theorem refines_iff : Refines A B ↔ A ⊆ B := Iff.rfl

/-- Reflexivity of refinement. -/
theorem Refines.refl : Refines A A := Set.Subset.refl A

/-- Transitivity of refinement. -/
theorem Refines.trans {C : BehSet Event} (hAB : Refines A B) (hBC : Refines B C) :
    Refines A C := Set.Subset.trans hAB hBC

end Order

/-! ## Law-restricted subclasses -/

/-- A behaviour set is *prefix-closed* if every prefix of a trace is also a
trace. Prefix closure is a safety property: an observable prefix cannot be
"forbidden" if the continuation is "allowed". -/
def PrefixClosed (P : BehSet Event) : Prop :=
  ∀ ts ts', ts ++ ts' ∈ P → ts ∈ P

/-- A behaviour set is *extension-closed* (or *non-terminating-free* in some
conventions) if every trace can be extended by at least one more event list. -/
def ExtensionClosed (P : BehSet Event) : Prop :=
  ∀ ts ∈ P, ∃ ts', ts ++ ts' ∈ P ∧ ts' ≠ []

end Silmaril.Machine.BehSet
