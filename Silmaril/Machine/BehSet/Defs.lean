module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.CompleteLattice.Lemmas
public import Silmaril.Machine.ObsTrace.Defs

/-! # Behaviour sets: a complete lattice on raw trace predicates

A *behaviour set* is a `Set Obs` for some observation type `Obs`. The
collection of all behaviour sets inherits the **complete lattice** on `Set`:

```
⊥  = ∅          (no behaviour ever)
⊤  = Set.univ   (every observation)
A ⊓ B = A ∩ B
A ⊔ B = A ∪ B
⊓ F = ⋂ F,  ⊔ F = ⋃ F
```

**Canonical specialisations.**

* `FinBehSet Event = BehSet (List Event)` — the classical finite-trace behaviour
  set, ordered by refinement (`⊆`). Used for SC/TSO inclusion theorems.
* `ObsBehSet Event = BehSet (ObsTrace Event)` — combines finite and infinite
  observations. Used when both finite and infinite executions matter.

**Refinement direction.** `A ≤ B` (`A ⊆ B`) means every observation admitted
by A is also admitted by B. We read `A ≤ B` as *"A refines B"*: A is a
stricter implementation that can only produce what B already allows. In
memory-model terms, SC ≤ TSO because SC permits fewer executions.

**Connecting `FinBehSet` to `ObsBehSet`.** `toObsBehSet` embeds a
`FinBehSet` into `ObsBehSet` by tagging each finite trace `ObsTrace.finite`.
The faithfulness theorem `toObsBehSet_le_iff` (in `BehSet.Thms`) confirms
this embedding is order-reflecting.

**Law-restricted subclasses.** Not every element of the complete lattice
satisfies useful semantic laws. We name the two most common closed families
(defined for `FinBehSet`):

* `PrefixClosed` — if `ts ++ ts'` is a trace, so is `ts`.
* `ExtensionClosed` — a liveness property: every trace has a nonempty extension.

Closure theorems state which lattice operations preserve each law.
-/

@[expose] public section

namespace Silmaril.Machine

universe v

open Silmaril.Machine.ObsTrace

/-- A behaviour set is a set of observations of type `Obs`. The underlying type
`Set Obs` already carries the complete lattice structure from
`Mathlib.Order.CompleteLattice`. This alias makes it easy to reason about
refinement and lattice operations in one place. -/
abbrev BehSet (Obs : Type v) : Type v := Set Obs

namespace BehSet

/-- Finite behaviour set: observations are finite event lists `List Event`.
The classical behaviour-set type for safety/liveness analyses and memory-model
refinement. `FinBehSet Event` is ordered by `⊆` (SC ≤ TSO). -/
abbrev FinBehSet (Event : Type v) : Type v := BehSet (List Event)

/-- Observation behaviour set: observations are `ObsTrace Event`, covering both
finite traces (`ObsTrace.finite`) and infinite traces (`ObsTrace.infinite`).
Use this when you need to reason about silently-diverging or genuinely-infinite
executions together with finite ones. -/
abbrev ObsBehSet (Event : Type v) : Type v := BehSet (ObsTrace Event)

/-! ## The refinement order

`A ≤ B` is set inclusion `A ⊆ B`: A's observations are a subset of B's.
Read: *A is a refinement of B* (A is at least as restrictive). -/

section Order

variable {Obs : Type v}
variable (A B : BehSet Obs)

/-- `A refines B`: every A-observation is a B-observation (A is more
restrictive). Works for any `BehSet Obs`. -/
abbrev Refines : Prop := A ⊆ B

theorem refines_iff : Refines A B ↔ A ⊆ B := Iff.rfl

/-- Reflexivity of refinement. -/
theorem Refines.refl : Refines A A := Set.Subset.refl A

/-- Transitivity of refinement. -/
theorem Refines.trans {C : BehSet Obs} (hAB : Refines A B) (hBC : Refines B C) :
    Refines A C := Set.Subset.trans hAB hBC

end Order

/-! ## Embedding `FinBehSet` into `ObsBehSet`

Every finite behaviour set has a canonical embedding into the observation
behaviour set that tags each finite trace `es` as `ObsTrace.finite es`. -/

section FinToObs

variable {Event : Type v}

/-- Lift a `FinBehSet` to an `ObsBehSet` by tagging each finite trace as
`ObsTrace.finite`. Injective: distinct finite traces map to distinct
observations. -/
def toObsBehSet (fin : FinBehSet Event) : ObsBehSet Event :=
  ObsTrace.finite '' fin

end FinToObs

/-! ## Law-restricted subclasses of `FinBehSet` -/

section Laws

variable {Event : Type v}

/-- A finite behaviour set is *prefix-closed* if every prefix of a trace is
also a trace. Prefix closure is a safety property: an observable prefix cannot
be "forbidden" if the continuation is "allowed". -/
def PrefixClosed (P : FinBehSet Event) : Prop :=
  ∀ ts ts', ts ++ ts' ∈ P → ts ∈ P

/-- A finite behaviour set is *extension-closed* (or *non-terminating-free* in
some conventions) if every trace can be extended by at least one more event list. -/
def ExtensionClosed (P : FinBehSet Event) : Prop :=
  ∀ ts ∈ P, ∃ ts', ts ++ ts' ∈ P ∧ ts' ≠ []

end Laws

end BehSet

end Silmaril.Machine
