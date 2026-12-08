module

public import Silmaril.Encoding.Lattice
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Partial decoders and their graph-extension order

A *partial decoder* from inputs `σ` to values `α` is a function
`d : σ → Option α`: `d s = some a` means that the input `s` decodes to `a`,
and `d s = none` means that `s` is rejected.  Character decoders
(`σ → Option Char`), byte-to-text decoders (`List UInt8 → Option String`) and
the token decoders of later modules are all instances.

## Order

`PDec σ α` is the type synonym of `σ → Option α` ordered by **graph
extension**: `d ≤ e` (`Extends d e`) when every input that `d` decodes is
decoded by `e` to the same value.  `d ≤ e` says that `d` is a *restriction*
(sub-decoder) of `e`; equivalently `e` extends `d`.  The synonym keeps this order
apart from the pointwise order Mathlib would put on `σ → Option α` when `α`
itself is ordered.

The graph `graph d = EncRel.ofDecoder d : EncRel σ α` is an order embedding into
the complete lattice of relations (`Silmaril.Encoding.Lattice`).  Its image is
exactly the relations that are functional in the carrier, `EncRel.Functional`:
one input has at most one value.  We call such relations and decoders
**deterministic**.  This is `EncRel.Functional`, *not* `EncRel.Deterministic`;
the latter is the encoder-side property that one value has at most one
spelling, which we call **uniquely representing** (`InjOnDom`).

`PDec σ α` is a meet-semilattice with bottom (the everywhere-rejecting decoder),
but not a lattice: two decoders that disagree on one input have no common
extension (`Thms`).  Below a fixed decoder everything is well behaved: the
restrictions `Set.Iic d` form a complete lattice, order-isomorphic to the
relations below `graph d`.

## Contents

* `Extends`, `PDec`, `graph`, `dom`, `IsTotal`, `Compatible`, `restrict`,
  `orElse`, `meet`, `ofFunctional`.
* Coverage vocabulary shared by all decoders: `covered`, `reps`, `UniqueRep`,
  `InjOnDom`.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

variable {σ α : Type}

/-! ## Graph extension -/

/-- `Extends d e`: `e` decodes every input that `d` decodes, to the same value.
Inputs that `d` rejects are unconstrained. -/
def Extends (d e : σ → Option α) : Prop := ∀ s a, d s = some a → e s = some a

/-- Partial decoders from `σ` to `α`, ordered by graph extension (`d ≤ e` iff
`Extends d e`). -/
def PDec (σ α : Type) : Type := σ → Option α

namespace PDec

/-- View a function as an element of the extension order. -/
def of (d : σ → Option α) : PDec σ α := d

/-- The underlying function. -/
def run (d : PDec σ α) : σ → Option α := d

@[simp] theorem run_of (d : σ → Option α) : (of d).run = d := rfl
@[simp] theorem of_run (d : PDec σ α) : of d.run = d := rfl

@[ext] theorem ext {d e : PDec σ α} (h : ∀ s, d.run s = e.run s) : d = e := funext h

instance : PartialOrder (PDec σ α) where
  le d e := Extends d.run e.run
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ s a h := h₂ s a (h₁ s a h)
  le_antisymm d e h₁ h₂ := by
    funext s
    show d.run s = e.run s
    cases hd : d.run s with
    | some a => exact (h₁ s a hd).symm
    | none =>
      cases he : e.run s with
      | none => rfl
      | some a => exact absurd (h₂ s a he) (by rw [hd]; simp)

theorem le_iff {d e : PDec σ α} : d ≤ e ↔ Extends d.run e.run := Iff.rfl

theorem of_le_of {d e : σ → Option α} : of d ≤ of e ↔ Extends d e := Iff.rfl

/-- The decoder that rejects every input: the least element. -/
instance : OrderBot (PDec σ α) where
  bot := of fun _ => none
  bot_le _ _ _ h := by simp [run, of] at h

@[simp] theorem run_bot (s : σ) : (⊥ : PDec σ α).run s = none := rfl

end PDec

/-! ## Graphs -/

/-- The graph of a decoder as an encoding relation: `graph d s a ↔ d s = some a`. -/
def graph (d : σ → Option α) : EncRel σ α := EncRel.ofDecoder d

/-- The inputs a decoder accepts. -/
def dom (d : σ → Option α) : Set σ := {s | (d s).isSome}

/-- A total decoder accepts every input. -/
def IsTotal (d : σ → Option α) : Prop := ∀ s, (d s).isSome

/-- Two decoders are compatible when they never decode one input to two
different values. -/
def Compatible (d e : σ → Option α) : Prop :=
  ∀ s a b, d s = some a → e s = some b → a = b

/-- `d` with its domain cut down to `S`: the restriction of `d` to `S`. -/
noncomputable def restrict (d : σ → Option α) (S : Set σ) : σ → Option α :=
  open Classical in fun s => if s ∈ S then d s else none

/-- Try `d`, and fall back to `e` on inputs that `d` rejects.  For compatible
decoders this is their least common extension. -/
def orElse (d e : σ → Option α) : σ → Option α := fun s =>
  match d s with
  | some a => some a
  | none => e s

/-- The common part of two decoders: defined where both agree. -/
def meet [DecidableEq α] (d e : σ → Option α) : σ → Option α := fun s =>
  if d s = e s then d s else none

/-- The decoder whose graph is a functional relation `E` (classical). -/
noncomputable def ofFunctional (E : EncRel σ α) : σ → Option α :=
  open Classical in fun s => if h : ∃ a, E s a then some (Classical.choose h) else none

/-! ## Coverage and representations -/

/-- The values a decoder produces. -/
def covered (d : σ → Option α) : Set α := {a | ∃ s, d s = some a}

/-- The inputs that decode to `a`: the representations of `a`. -/
def reps (d : σ → Option α) (a : α) : Set σ := {s | d s = some a}

/-- `a` has exactly one representation.  Meaningful for non-injective
decoders: some values may be uniquely represented while others are not. -/
def UniqueRep (d : σ → Option α) (a : α) : Prop := ∃! s, d s = some a

/-- Every value has at most one representation: `d` is injective on its
domain.  (This is `EncRel.Deterministic (graph d)`.) -/
def InjOnDom (d : σ → Option α) : Prop :=
  ∀ ⦃s s' : σ⦄ ⦃a : α⦄, d s = some a → d s' = some a → s = s'

end Silmaril.Formats.TextDecoder
