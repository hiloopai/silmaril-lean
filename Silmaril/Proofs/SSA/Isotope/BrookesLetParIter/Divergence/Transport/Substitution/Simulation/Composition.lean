module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Thms

@[expose] public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes.Divergence

variable {A B : Type}

def parallel (p : Lowered A) (q : Lowered B) : Lowered (A × B) :=
  ⟨_, (p.entry, q.entry), p.machine.parallel q.machine⟩

def iterate (seed : Lowered A) (body : A → Lowered (B ⊕ A)) : Lowered B :=
  ⟨_, .inl seed.entry,
    seed.machine.iterateMachines (fun a => (body a).machine) (fun a => (body a).entry)⟩

namespace Simulates

variable {p q r : Lowered A}

theorem refl (p : Lowered A) : p.Simulates p :=
  ⟨Machine.WeakSimulation.refl p.machine, PUnit.unit, rfl⟩

theorem trans (hp : p.Simulates q) (hq : q.Simulates r) : p.Simulates r := by
  obtain ⟨ps, pk, ph⟩ := hp
  obtain ⟨qs, qk, qh⟩ := hq
  exact ⟨ps.trans qs, (qk, pk), q.entry, ph, qh⟩

theorem bind {l r : A → Lowered B} (h : p.Simulates q) (hn : ∀ a, (l a).Simulates (r a)) :
    (p.bind l).Simulates (q.bind r) := by
  obtain ⟨first, rank, hfirst⟩ := h
  choose sim ranks related using hn
  let next := Machine.WeakSimulation.indexed sim
  have entries (a : A) : ∃ k, next.relates k ⟨a, (l a).entry⟩ ⟨a, (r a).entry⟩ :=
    ⟨⟨a, ranks a⟩, .member (related a)⟩
  exact ⟨first.bind next _ _ entries, .inl rank, .first hfirst⟩

theorem parallel {l r : Lowered B} (h : p.Simulates q) (hn : l.Simulates r) :
    (Simulation.parallel p l).Simulates (Simulation.parallel q r) := by
  obtain ⟨left, lrank, hl⟩ := h
  obtain ⟨right, rrank, hr⟩ := hn
  exact ⟨left.parallel right, (lrank, rrank), hl, hr⟩

theorem iterate {l r : A → Lowered (B ⊕ A)} (h : p.Simulates q)
    (hn : ∀ a, (l a).Simulates (r a)) :
    (Simulation.iterate p l).Simulates (Simulation.iterate q r) := by
  obtain ⟨seed, rank, hseed⟩ := h
  choose sim ranks related using hn
  exact ⟨seed.iterateMachines sim _ _ (fun a => ⟨ranks a, related a⟩), .inl rank, .first hseed⟩

theorem observationsLE (h : p.Simulates q) : p.machine.ObservationsLE p.entry q.machine q.entry :=
  let ⟨sim, _, related⟩ := h; sim.observationsLE related

end Simulates

namespace MutuallySimulates

variable {p q r : Lowered A}

theorem refl (p : Lowered A) : p.MutuallySimulates p :=
  ⟨Simulates.refl p, Simulates.refl p⟩

theorem symm (h : p.MutuallySimulates q) : q.MutuallySimulates p :=
  ⟨h.2, h.1⟩

theorem trans (hp : p.MutuallySimulates q) (hq : q.MutuallySimulates r) : p.MutuallySimulates r :=
  ⟨Simulates.trans hp.1 hq.1, Simulates.trans hq.2 hp.2⟩

theorem bind {l r : A → Lowered B} (h : p.MutuallySimulates q)
    (hn : ∀ a, (l a).MutuallySimulates (r a)) : (p.bind l).MutuallySimulates (q.bind r) :=
  ⟨Simulates.bind h.1 (fun a => (hn a).1), Simulates.bind h.2 (fun a => (hn a).2)⟩

theorem parallel {l r : Lowered B} (h : p.MutuallySimulates q) (hn : l.MutuallySimulates r) :
    (Simulation.parallel p l).MutuallySimulates (Simulation.parallel q r) :=
  ⟨Simulates.parallel h.1 hn.1, Simulates.parallel h.2 hn.2⟩

theorem iterate {l r : A → Lowered (B ⊕ A)} (h : p.MutuallySimulates q)
    (hn : ∀ a, (l a).MutuallySimulates (r a)) :
    (Simulation.iterate p l).MutuallySimulates (Simulation.iterate q r) :=
  ⟨Simulates.iterate h.1 (fun a => (hn a).1), Simulates.iterate h.2 (fun a => (hn a).2)⟩

end MutuallySimulates

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation
