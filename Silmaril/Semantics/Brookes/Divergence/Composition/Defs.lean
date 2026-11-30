module

public import Silmaril.Semantics.Brookes.Divergence.Defs

/-! # Sequencing and feedback of shared-store machines -/

@[expose] public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w x y

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x}

/-- Return a value without taking a machine step. -/
def Machine.returning (a : A) : Machine Store Unit A where
  inspect _ := .inl a

/-- Sequence two machines. The first return silently selects the entry into
the second machine. The two phases share the current store. -/
def Machine.bind {Y : Type y} (first : Machine Store X A) (next : Machine Store Y B)
    (entry : A → Y) : Machine Store (X ⊕ Y) B where
  inspect
    | .inl x => match first.inspect x with
      | .inl a => .inr (Round.pure (.inr (entry a)))
      | .inr round => .inr (round.map Sum.inl)
    | .inr y => (next.inspect y).map id (Round.map Sum.inr)

/-- Give each member of a machine family its own controls. An active step
keeps the index of the current member. -/
def Machine.indexed {Y : A → Type y} (family : (a : A) → Machine Store (Y a) B) :
    Machine Store (Sigma Y) B where
  inspect state :=
    ((family state.1).inspect state.2).map id (Round.map (Sigma.mk state.1))

/-- Run the selected body at its current control. A body return on the right
silently dispatches into the entry for the new feedback value. -/
def Machine.feedback {Y : A → Type y}
    (body : (a : A) → Machine Store (Y a) (B ⊕ A)) (entry : (a : A) → Y a) :
    Machine Store (Sigma Y) B where
  inspect state :=
    match (body state.1).inspect state.2 with
    | .inl (.inl b) => .inl b
    | .inl (.inr a) => .inr (Round.pure ⟨a, entry a⟩)
    | .inr round => .inr (round.map (Sigma.mk state.1))

/-- The seed runs once, followed by as many body invocations as it takes to
return, block, or produce an infinite run. -/
def Machine.iterateMachines {Y : A → Type y} (seed : Machine Store X A)
    (body : (a : A) → Machine Store (Y a) (B ⊕ A)) (entry : (a : A) → Y a) :
    Machine Store (X ⊕ Sigma Y) B :=
  seed.bind (Machine.feedback body entry) (fun a => ⟨a, entry a⟩)

/-- Change the controls of a run along a label-preserving step map. The store
and label sequences, including all silent steps, are reused literally. -/
def Machine.InfiniteRun.mapControl {Y : Type y} {part : Machine Store X A}
    {host : Machine Store Y B} {x : X} {initial : Store} (run : part.InfiniteRun x initial)
    (embed : X → Y)
    (step : ∀ ⦃x label next⦄, part.Steps x label next → host.Steps (embed x) label (embed next)) :
    host.InfiniteRun (embed x) initial where
  control := embed ∘ run.control
  store := run.store
  label := run.label
  starts := congrArg embed run.starts
  initialStore := run.initialStore
  steps n := step (run.steps n)
  realizes := run.realizes

end Silmaril.Semantics.Brookes.Divergence
