module

public import Silmaril.Semantics.NondeterministicTrace.Finite.Thms
public import Mathlib.Algebra.Group.PUnit

/-!
# Interpreting an iteration by local, labelled transitions

`TraceView` specifies how to expose **one** computation of a loop body
as possible transitions from the current configuration. The law about
iteration is additional structure. It does not follow from just specifying
a fixed point. `paths` and `least` never call the source iteration.
-/

@[expose] public section
namespace Silmaril.Semantics.NondeterministicTrace

open Silmaril.Elgot
universe u

/-- A faithful finite-trace interpretation. Configurations can include
external state. Results can include state and explicit exception tags. -/
structure TraceView (M : Type u → Type u) (W : Type u) [Iterate M] [Monoid W] where
  Input : Type u
  Config : Type u → Type u
  Result : Type u → Type u
  init {A : Type u} : A → Input → Config A
  pc {A : Type u} : Config A → A
  pc_init {A : Type u} (a : A) (s : Input) : pc (init a s) = a
  read {B : Type u} : M B → Input → Set (Result B × W)
  faithful {B : Type u} : Function.Injective (read (B := B))
  edge {A B : Type u} : M (B ⊕ A) → Config A → Finite W (Result B ⊕ Config A)
  read_iter {A B : Type u} (f : A → M (B ⊕ A)) (a : A) (s : Input) :
    read (iter f a) s = Finite.outcomes (iter (fun c => edge (f (pc c)) c) (init a s))

namespace TraceView

variable {M : Type u → Type u} {W : Type u} [Iterate M] [Monoid W]
  (E : TraceView M W) {A B : Type u}

abbrev Observations (B : Type u) := E.Input → Set (E.Result B × W)

def transitions (f : A → M (B ⊕ A)) (c : E.Config A) :=
  E.edge (f (E.pc c)) c

/-- Inductive finite paths. The products of the logs follow execution order. -/
def paths (f : A → M (B ⊕ A)) (a : A) : E.Observations B :=
  fun s => {p | Finite.Runs (E.transitions f) (E.init a s) p.1 p.2}

/-- Least solution in the complete lattice of sets, ordered pointwise
by inclusion at **all** configurations. -/
def least (f : A → M (B ⊕ A)) (a : A) : E.Observations B :=
  fun s => (Finite.unfoldLoop (E.transitions f)).lfp (E.init a s)

/-- A partial computation has at most one outcome and no log. -/
def ofPart (p : Part A) : Finite PUnit.{u + 1} A :=
  Finite.ofOutcomes {x | x.1 ∈ p}

/-- All possible outcomes of a set computation with trivial logs. -/
def ofSet (p : SetM A) : Finite PUnit.{u + 1} A :=
  Finite.ofOutcomes {x | x.1 ∈ p.run}

end TraceView
end Silmaril.Semantics.NondeterministicTrace
