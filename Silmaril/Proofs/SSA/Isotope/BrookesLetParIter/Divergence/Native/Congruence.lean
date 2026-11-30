module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes.Divergence

private def Simulates {A : Type} (p q : Lowered A) : Prop :=
  ∃ sim : Machine.WeakSimulation.{0, 0, 0, 0, 0} p.machine q.machine,
    ∃ rank, sim.relates rank p.entry q.entry

private theorem simulates_bind {A B : Type} {p q : Lowered A} {k l : A → Lowered B}
    (h : Simulates p q) (next : ∀ a, Simulates (k a) (l a)) :
    Simulates (p.bind k) (q.bind l) := by
  obtain ⟨seed, rank, related⟩ := h
  let family a := Classical.choose (next a)
  have entries (a : A) : ∃ r, (family a).relates r (k a).entry (l a).entry :=
    Classical.choose_spec (next a)
  let sim := seed.bind (Machine.WeakSimulation.indexed family)
    (fun a => ⟨a, (k a).entry⟩) (fun a => ⟨a, (l a).entry⟩)
    (fun a => (entries a).elim fun r hr => ⟨⟨a, r⟩, .member hr⟩)
  exact ⟨sim, .inl rank, .first related⟩

theorem mutual_bind {A B : Type} {p q : Lowered A} {k l : A → Lowered B}
    (h : p.MutuallySimulates q) (next : ∀ a, (k a).MutuallySimulates (l a)) :
    (p.bind k).MutuallySimulates (q.bind l) :=
  ⟨simulates_bind h.1 (fun a => (next a).1), simulates_bind h.2 (fun a => (next a).2)⟩

@[expose] def iterate {A B : Type} (p : Lowered A) (body : A → Lowered (B ⊕ A)) : Lowered B :=
  ⟨_, .inl p.entry, p.machine.iterateMachines (fun a => (body a).machine) (fun a => (body a).entry)⟩

private theorem simulates_iterate {A B : Type} {p q : Lowered A} {k l : A → Lowered (B ⊕ A)}
    (h : Simulates p q) (next : ∀ a, Simulates (k a) (l a)) :
    Simulates (iterate p k) (iterate q l) := by
  obtain ⟨seed, rank, related⟩ := h
  let family a := Classical.choose (next a)
  have entries (a : A) : ∃ r, (family a).relates r (k a).entry (l a).entry :=
    Classical.choose_spec (next a)
  let sim := seed.iterateMachines family (fun a => (k a).entry) (fun a => (l a).entry) entries
  exact ⟨sim, .inl rank, .first related⟩

theorem mutual_iterate {A B : Type} {p q : Lowered A} {k l : A → Lowered (B ⊕ A)}
    (h : p.MutuallySimulates q) (next : ∀ a, (k a).MutuallySimulates (l a)) :
    (iterate p k).MutuallySimulates (iterate q l) :=
  ⟨simulates_iterate h.1 (fun a => (next a).1), simulates_iterate h.2 (fun a => (next a).2)⟩

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native
