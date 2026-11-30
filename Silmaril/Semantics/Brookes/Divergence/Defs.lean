module

public import Silmaril.Semantics.Brookes.Defs

/-! # Finite and infinite executions of shared-store iteration -/

@[expose] public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w x y

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Y : Type y}

/-- An administrative step, or an observed store transition. An atomic read can
be visible even when its input and output stores agree. -/
inductive Label (Store : Type u) where
  | silent
  | visible (edge : Transition Store)

/-- An administrative step preserves the current store. -/
def Label.Realizes (label : Label Store) (s t : Store) : Prop :=
  match label with
  | .silent => s = t
  | .visible edge => edge = (s, t)

/-- The raw observation made by one step. -/
def Label.trace : Label Store → Trace Store
  | .silent => []
  | .visible edge => [edge]

/-- One silent or atomic call that supplies a value to its caller. -/
structure Round (Store : Type u) (A : Type v) where
  step : Label Store → A → Prop

def Round.pure (a : A) : Round Store A :=
  ⟨fun label result => label = .silent ∧ result = a⟩

def Round.atomic (step : Store → Store → A → Prop) : Round Store A :=
  ⟨fun label result => match label with
    | .silent => False
    | .visible (s, t) => step s t result⟩

def Round.map (f : A → B) (round : Round Store A) : Round Store B :=
  ⟨fun label b => ∃ a, round.step label a ∧ f a = b⟩

/-- For finite compatibility, a silent step contributes an identity transition
before Brookes closure. -/
def Round.completed (round : Round Store A) : Behavior Store A :=
  Behavior.atomic fun s t a => ∃ label, round.step label a ∧ label.Realizes s t

/-- Each control either returns or offers a relation of outgoing steps.
An active control with no enabled step is stuck. -/
structure Machine (Store : Type u) (X : Type x) (A : Type v) where
  inspect : X → A ⊕ Round Store X

def Machine.Steps (machine : Machine Store X A) (x : X) (label : Label Store) (next : X) :
    Prop :=
  match machine.inspect x with
  | .inl _ => False
  | .inr round => round.step label next

/-- The seed runs once. The body returns on the left and feeds back on the right. -/
def Machine.iterate (seed : Round Store X) (body : X → Round Store (A ⊕ X)) :
    Machine Store (Option (A ⊕ X)) A where
  inspect
    | none => .inr (seed.map fun x => some (.inr x))
    | some (.inl a) => .inl a
    | some (.inr x) => .inr ((body x).map some)

/-- Run one round, then return its result. -/
def Machine.once (round : Round Store A) : Machine Store (Option A) A where
  inspect
    | none => .inr (round.map some)
    | some a => .inl a

/-- Schedule one enabled branch at a time on the same store. A finished branch
waits for its partner. The scheduler places no fairness constraint on runs. -/
def Machine.parallel (left : Machine Store X A) (right : Machine Store Y B) :
    Machine Store (X × Y) (A × B) where
  inspect pair :=
    match left.inspect pair.1, right.inspect pair.2 with
    | .inl a, .inl b => .inl (a, b)
    | _, _ => .inr ⟨fun label next =>
        (left.Steps pair.1 label next.1 ∧ next.2 = pair.2) ∨
        (right.Steps pair.2 label next.2 ∧ next.1 = pair.1)⟩

/-- A finite execution to a return. Words are open: the environment can
intervene at a join. The terminal control contributes an identity transition. -/
inductive Machine.Finishes (machine : Machine Store X A) : X → Trace Store → A → Prop where
  | done {x a} (h : machine.inspect x = .inl a) (s : Store) :
      Finishes machine x [(s, s)] a
  | step {x next label s t trace a} (h : machine.Steps x label next)
      (realizes : label.Realizes s t) (tail : Finishes machine next trace a) :
      Finishes machine x ((s, t) :: trace) a

/-- Close the finite paths under the existing Brookes word rules. -/
def Machine.completed (machine : Machine Store X A) (x : X) : Behavior Store A :=
  Behavior.generate (machine.Finishes x)

/-- An infinite execution is one coherent path, with a single store threaded
through every microstep. No Brookes closure is applied to this path. -/
structure Machine.InfiniteRun (machine : Machine Store X A) (x : X) (initial : Store) where
  control : Nat → X
  store : Nat → Store
  label : Nat → Label Store
  starts : control 0 = x
  initialStore : store 0 = initial
  steps : ∀ n, machine.Steps (control n) (label n) (control (n + 1))
  realizes : ∀ n, (label n).Realizes (store n) (store (n + 1))

variable {machine : Machine Store X A} {x : X} {initial : Store}

/-- Project a finite initial segment to the raw visible transition word. -/
def Machine.InfiniteRun.prefix (run : machine.InfiniteRun x initial) : Nat → Trace Store
  | 0 => []
  | n + 1 => run.prefix n ++ (run.label n).trace

def Machine.InfiniteRun.Productive (run : machine.InfiniteRun x initial) : Prop :=
  ∀ n, ∃ k ≥ n, ∃ edge, run.label k = .visible edge

/-- Observe the entire visible word by its family of literal list prefixes,
witnessed by one execution with infinitely many visible steps. -/
def Machine.Productive (machine : Machine Store X A) (x : X) (initial : Store)
    (prefixes : Trace Store → Prop) : Prop :=
  ∃ run : machine.InfiniteRun x initial, run.Productive ∧
    ∀ trace, prefixes trace ↔ ∃ n, run.prefix n = trace

/-- Observe a finite visible prefix followed by infinitely many silent steps. -/
def Machine.SilentDivergence (machine : Machine Store X A) (x : X) (initial : Store)
    (visible : Trace Store) : Prop :=
  ∃ (run : machine.InfiniteRun x initial) (n : Nat),
    run.prefix n = visible ∧ ∀ k ≥ n, run.label k = .silent

/-- No closed finite return and no infinite run from the given store. -/
def Machine.NoBehavior (machine : Machine Store X A) (x : X) (initial : Store) : Prop :=
  (¬∃ final a, (machine.completed x).completes initial final a) ∧
    ¬Nonempty (machine.InfiniteRun x initial)

/-- May refinement orders pointed machines by inclusion. The lower machine
admits only observations admitted by the upper machine. -/
def Machine.ObservationsLE (p : Machine Store X A) (x : X) (q : Machine Store Y A) (y : Y) :
    Prop :=
  (∀ ⦃trace result⦄, (p.completed x).accepts trace result → (q.completed y).accepts trace result) ∧
    (∀ initial prefixes, p.Productive x initial prefixes → q.Productive y initial prefixes) ∧
    (∀ initial visible, p.SilentDivergence x initial visible → q.SilentDivergence y initial visible)

end Silmaril.Semantics.Brookes.Divergence
