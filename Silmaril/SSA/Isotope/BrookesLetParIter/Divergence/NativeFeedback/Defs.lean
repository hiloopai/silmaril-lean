module

public import Silmaril.Semantics.Brookes.Divergence.Composition.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs

/-! # The iterated schedulers compared by codiagonal and naturality -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback

open Silmaril.Semantics.Brookes.Divergence

universe u

variable {Store : Type u} {A B C : Type}

/-- A shared-store machine packaged with its entry. -/
structure Pointed (Store : Type u) (A : Type) where
  Control : Type
  entry : Control
  machine : Machine Store Control A

namespace Pointed

abbrev returning (a : A) : Pointed Store A :=
  ⟨Unit, (), Machine.returning a⟩

abbrev bind (p : Pointed Store A) (k : A → Pointed Store B) : Pointed Store B :=
  ⟨_, .inl p.entry, p.machine.bind (Machine.indexed fun a => (k a).machine)
    (fun a => ⟨a, (k a).entry⟩)⟩

abbrev iterate (p : Pointed Store A) (body : A → Pointed Store (B ⊕ A)) : Pointed Store B :=
  ⟨_, .inl p.entry, p.machine.iterateMachines (fun a => (body a).machine) (fun a => (body a).entry)⟩

/-- The result injection runs as a silent continuation, as in native lowering. -/
abbrev map (p : Pointed Store A) (f : A → B) : Pointed Store B :=
  p.bind fun a => returning (f a)

/-- Both directions relate the two entries at every store. -/
def MutuallySimulates (p q : Pointed Store A) : Prop :=
  (∃ sim : Machine.WeakSimulation.{u, 0, 0, 0, 0} p.machine q.machine,
    ∃ rank, sim.relates rank p.entry q.entry) ∧
  (∃ sim : Machine.WeakSimulation.{u, 0, 0, 0, 0} q.machine p.machine,
    ∃ rank, sim.relates rank q.entry p.entry)

end Pointed

abbrev codiagonalNested (seed : Pointed Store A) (body : A → Pointed Store ((B ⊕ A) ⊕ A)) :
    Pointed Store B :=
  seed.iterate fun a => (Pointed.returning a).iterate body

abbrev codiagonalBranch : (B ⊕ A) ⊕ A → Pointed Store (B ⊕ A) := fun
  | .inl ba => .returning ba
  | .inr a => (Pointed.returning a).map Sum.inr

abbrev codiagonalFlat (seed : Pointed Store A) (body : A → Pointed Store ((B ⊕ A) ⊕ A)) :
    Pointed Store B :=
  seed.iterate fun a => (body a).bind codiagonalBranch

abbrev naturalityAfter (seed : Pointed Store A) (body : A → Pointed Store (B ⊕ A))
    (k : B → Pointed Store C) : Pointed Store C :=
  (seed.iterate body).bind k

abbrev naturalityBranch (k : B → Pointed Store C) : B ⊕ A → Pointed Store (C ⊕ A) := fun
  | .inl b => (k b).map Sum.inl
  | .inr a => (Pointed.returning a).map Sum.inr

abbrev naturalityInside (seed : Pointed Store A) (body : A → Pointed Store (B ⊕ A))
    (k : B → Pointed Store C) : Pointed Store C :=
  seed.iterate fun a => (body a).bind (naturalityBranch k)

end Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback
