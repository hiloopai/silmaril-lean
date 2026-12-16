module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Machine

/-!
# Observing complete exchanges and exact endpoints

Fix a run's replies, leaving the ambient primitive interpretation
nondeterministic. Replay counts completed exchanges, never admin steps.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested.Trace

open Silmaril.Isotope LambdaSSA.Resumption
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile}

structure Exchange (Φ : Type u) (α : Type v) where
  op : Φ
  arg : Value α
  reply : Value α

abbrev Script (Φ : Type u) (α : Type v) := Nat → Option (Exchange Φ α)

def finite (xs : List (Exchange Φ α)) : Script Φ α := fun i => xs[i]?

def infinite (xs : Nat → Exchange Φ α) : Script Φ α := fun i => some (xs i)

/-- One tick supplies exactly the prescribed response to the prescribed
call. A missing row supplies no response. -/
def replay (xs : Script Φ α) (op : Φ) (arg : Value α) (i : Nat) (reply : Value α) (j : Nat) : Prop :=
  xs i = some ⟨op, arg, reply⟩ ∧ j = i + 1

/-- A state at each exchange boundary. Every specified reply must be
admitted by the original model, including the recorded store change. -/
def Admits (I : Φ → Value α → σ → Value α → σ → Prop) (xs : Script Φ α) (state : Nat → σ) : Prop :=
  ∀ i e, xs i = some e → I e.op e.arg (state i) e.reply (state (i + 1))

def execute (xs : Script Φ α) (env : Env α) (r : Region p Φ) : Outcomes Nat (Jump α) :=
  (runs (replay xs) (fun _ _ _ _ => False) (fun _ _ _ => False)).region env r

/-- Every exchange up to the given length is offered at its prescribed
position. The stream theorem proves coherence of these finite tests. -/
def Consumes (xs : Script Φ α) (env : Env α) (r : Region p Φ) (n : Nat) : Prop :=
  ∀ i, i < n → ∃ e, xs i = some e ∧ Offers (replay xs) env r 0 e.op e.arg i

/-- A single native execution visits every cursor. The cursor can
advance only by making the required call and taking its reply. -/
def Productive (xs : Script Φ α) (a : Control α Φ) : Prop :=
  ∃ (c : Nat → Control α Φ) (m : Nat → Nat), c 0 = a ∧ m 0 = 0 ∧
    (∀ i, Step (replay xs) (c i) (m i) (c (i + 1)) (m (i + 1))) ∧ ∀ n, ∃ i, m i = n

/-- Infinitely many purely administrative transitions. -/
def Spins (a : Control α Φ) : Prop :=
  ∃ c : Nat → Control α Φ, c 0 = a ∧ ∀ i, Admin (c i) (c (i + 1))

/-- A raw machine shape failure or abort. Test structural progress
independently of the primitive relation. -/
def Stuck (a : Control α Φ) : Prop :=
  (∀ b, ¬ Admin a b) ∧ (∀ f x k, a ≠ .request f x k) ∧ (∀ i x, a ≠ doneRegion i x)

end Silmaril.SSA.IndexedLambdaSSA.Nested.Trace
