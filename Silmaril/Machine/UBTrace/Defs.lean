module

public import Silmaril.Foundations.InfiniteTrace
public import Silmaril.Machine.Memory.Defs
public import Silmaril.Prelude.UB.Defs
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Set.Basic

/-! # UB-aware trace slices and the forgetful functor

A `UBRun Event` is a single execution outcome: a *completed* run (finite,
no UB), a run that hits *undefined behaviour* after an exact observed prefix,
or a *diverging* (genuinely infinite) run.

The **forgetful functor** `UBBeh.forget` interprets UB as an arbitrary
continuation: a run that hits UB after prefix `pfx` maps to every possible
continuation that begins with `pfx`.  This yields a monotone map

    UBBeh.forget : Set (UBRun Event) → Set (Continuation Event)

that is a **functor** between the preorder categories
`(Set (UBRun Event), ⊆) ⥤ (Set (Continuation Event), ⊆)`.

## Five verified properties (proved in `Thms`)

1. **Erasure identity**: on UB-free behaviors, `forget` does not expand
   any run beyond its exact events.
2. **Empty-prefix UB = unrestricted**: `ubAfter []` maps to all continuations.
3. **Suffix freedom**: the prefix before UB is fixed; only the *suffix* is
   free.
4. **Monotonicity**: `B ⊆ B' → B.forget ⊆ B'.forget`.
5. **Functoriality**: `forget` is a Mathlib `Functor` between preorder
   categories (identity and composition laws).

## No-UB WP (safety, not termination)

`UBBeh.ubFree` says no run in a behavior has UB.  This is a *safety*
property (the absence of UB cannot occur), not a termination guarantee.
It bridges to the existing `NoUB` framework from `Silmaril.Prelude.UB.Defs`.

`WP_noUB` is the trace-specific Kleisli form: for a step `k : α → UBRun Event`,
`WP_noUB k a` holds iff `k a` has no UB.  `ubReadByte` is a concrete
verified example connecting the `Machine.Memory` reader to this predicate.

## Memory API connection

`ubReadByte` is a concrete Kleisli step wrapping `Memory.readByte?` as a
`UBRun UInt8`.

**Interpretation**: this module models a missing memory byte
(`readByte? addr = none`) as UB **under one specific reading**: that of an
initialized memory, where every accessible address has a defined value.
Other memory models (e.g. `Memory.Uninit`) give a different account of
holes.  `Thms` proves `ubReadByte_WP_noUB` only for the `Machine.Memory`
deterministic model.  Do not rely on this interpretation for models that
treat holes as non-UB (e.g. PNVI or uninitialized-value semantics).

## Coordination with the finite/infinite trace seam

`UBRun.infinite str` represents a run that emits an *observable* infinite
stream `str : Nat → Event`.  Purely silent divergence (no events) is
distinct and should be modelled by the owner of the finite/infinite trace
seam (task b1742928); this module is compatible with both a "diverging with
events" and a "diverging silently" reading by choosing `Event = Unit` for
the latter.  The `terminalPrefix` accessor makes the distinction explicit:
it returns `none` for infinite runs, signalling the absence of a finite
terminal prefix.
-/

@[expose] public section

namespace Silmaril.Machine.UBTrace

open CategoryTheory

universe u

/-! ## 1.  Continuation: the erased run type -/

/-- A possible (erased) continuation: a finite completed event list, or a
genuinely infinite event stream.  This is the codomain of the forgetful
functor; both constructors are present so that genuinely-infinite runs and
unbounded UB-tailed runs are distinguishable after erasure. -/
inductive Continuation (Event : Type u) : Type u where
  /-- A run that produced this finite list of events, then terminated. -/
  | finite   : List Event → Continuation Event
  /-- A run that diverged, producing this infinite stream of events. -/
  | infinite : (Nat → Event) → Continuation Event

/-! ## 2.  UBRun: the UB-aware single-run type -/

/-- A single UB-aware run.
- `complete evs`: the run terminated normally with the event list `evs`.
- `ubAfter pfx`: the run observed the prefix `pfx` exactly, then hit UB.
  What can happen after `pfx` is unrestricted.
- `infinite str`: the run diverged, emitting the observable event stream `str`.
  For purely silent divergence (no events), use `Event = Unit` or see the
  finite/infinite trace seam (b1742928).

`complete` and `infinite` are UB-free; `ubAfter` is not. -/
inductive UBRun (Event : Type u) : Type u where
  /-- Completed run; the full event list is `evs`. -/
  | complete : List Event → UBRun Event
  /-- UB after the exact observed prefix `pfx`. -/
  | ubAfter  : List Event → UBRun Event
  /-- Diverging run with observable event stream `str`. -/
  | infinite : (Nat → Event) → UBRun Event

namespace UBRun

variable {Event : Type u}

/-- `r.isUB` holds exactly when `r` hit undefined behaviour. -/
def isUB : UBRun Event → Prop
  | ubAfter _ => True
  | complete _ | infinite _ => False

instance (r : UBRun Event) : Decidable r.isUB :=
  match r with
  | ubAfter  _ => isTrue trivial
  | complete _ => isFalse id
  | infinite _ => isFalse id

/-- Register `UBRun` in the existing `RecognizesUB` framework; `IsUB = isUB`. -/
instance instRecognizesUB : RecognizesUB (UBRun Event) := ⟨isUB⟩

/-- The terminal prefix of a run:
- `some evs` for a completed run (the whole event list is the terminal prefix).
- `some pfx` for a UB run (the exact observed prefix before UB).
- `none` for a diverging run, which has *no* finite terminal prefix.

Using `Option` avoids the misleading convention of returning `[]` for
infinite runs (which would conflate "observed nothing" with "did not
terminate"). -/
def terminalPrefix : UBRun Event → Option (List Event)
  | complete evs => some evs
  | ubAfter  pfx => some pfx
  | infinite _   => none

/-- A stream `str` has `pfx` as a prefix iff its first `pfx.length` entries
match `pfx` pointwise. -/
def streamHasPrefix (pfx : List Event) (str : Nat → Event) : Prop :=
  ∀ i (h : i < pfx.length), str i = pfx[i]'h

/-- The possible continuations implied by a run after *forgetting* UB.
- `complete evs` maps to its unique finite continuation `{.finite evs}`.
- `ubAfter pfx` maps to every continuation whose first `pfx.length` entries
  match `pfx`; this includes both finite completions `pfx ++ sfx` (for any
  `sfx : List Event`) and infinite streams beginning with `pfx`.
- `infinite str` maps to its unique infinite continuation `{.infinite str}`.

This is the per-run object map of the forgetful functor. -/
def toContinuations : UBRun Event → Set (Continuation Event)
  | complete evs => {.finite evs}
  | ubAfter  pfx => {c | ∃ sfx : List Event, c = .finite (pfx ++ sfx)} ∪
                    {c | ∃ str : Nat → Event, c = .infinite str ∧ streamHasPrefix pfx str}
  | infinite str => {.infinite str}

end UBRun

/-! ## 3.  UBBeh: sets of UB-aware runs -/

/-- A UB-aware behavior: a set of UB-aware runs from some initial state. -/
abbrev UBBeh (Event : Type u) := Set (UBRun Event)

/-- Lift the per-run forgetful map to behavior sets: the union over all runs
of their possible continuations.  This is the object map of the forgetful
functor. -/
def UBBeh.forget {Event : Type u} (B : UBBeh Event) : Set (Continuation Event) :=
  ⋃ r ∈ B, r.toContinuations

/-- A behavior is **UB-free** if none of its runs exhibits undefined behaviour. -/
def UBBeh.ubFree {Event : Type u} (B : UBBeh Event) : Prop :=
  ∀ r ∈ B, ¬ r.isUB

/-! ## 4.  No-UB WP / safety connection -/

/-- `ubFree` rephrased using `NoUB` from the existing UB framework.
Bridges the per-run `NoUB` predicate (`Silmaril.Prelude.UB.Defs`) and the
per-behavior `ubFree`.  This is a *safety* property (no UB possible), not
a termination guarantee. -/
theorem UBBeh.ubFree_iff_allNoUB {Event : Type u} (B : UBBeh Event) :
    B.ubFree ↔ ∀ r ∈ B, NoUB r := Iff.rfl

/-- **Trace-specific no-UB WP (Kleisli form).**  `WP_noUB k a` holds iff the
Kleisli step `k a` has no UB.  This is a *safety* characterization: it says
UB cannot occur for input `a`, not that `k a` terminates or returns a
specific result.

This is a thin specialization of the `NoUB` predicate to the Kleisli setting.
Generic WP algorithms over all five standard postconditions belong to the
ordered-monad layer (task 2d892a63); this definition provides only the
trace-specific, UB-absence slice. -/
def WP_noUB {α Event : Type u} (k : α → UBRun Event) (a : α) : Prop :=
  NoUB (k a)

/-! ## 5.  Memory API connection -/

/-- A memory address is *defined* (safe to read under the initialized-memory
interpretation) iff `readByte?` succeeds.  Links the UB-safety language to
the existing `Memory.readByte?` reader API. -/
def Memory.locationDefined (m : Machine.Memory) (address : Nat) : Prop :=
  (m.readByte? address).isSome

/-- **Concrete Kleisli step: memory byte read.**  Under the initialized-memory
interpretation, `ubReadByte m addr` completes with the byte `[b]` if
`readByte? addr = some b`, and hits UB (after the empty observed prefix) if
`readByte? addr = none`.

**Interpretation**: the `none` → `ubAfter []` path models the specific
assumption that *every missing byte is UB*, appropriate for the deterministic
`Machine.Memory` model.  It is not a universal claim; `Memory.Uninit` and
PNVI-based models handle holes differently.

The Event type is `UInt8`: the event emitted by a successful read is the
byte value read. -/
def ubReadByte (m : Machine.Memory) (addr : Nat) : UBRun UInt8 :=
  match m.readByte? addr with
  | some b => .complete [b]
  | none   => .ubAfter []

end Silmaril.Machine.UBTrace
