module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Defs
import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Contextual

open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes.Divergence

variable {A B : Type}

private def Simulates (p q : Lowered A) : Prop :=
  ∃ sim : Machine.WeakSimulation.{0, 0, 0, 0, 0} p.machine q.machine,
    ∃ rank, sim.relates rank p.entry q.entry

private theorem bind_simulates {p q : Lowered A} {left right : A → Lowered B}
    (h : Simulates p q) (entries : ∀ a, Simulates (left a) (right a)) :
    Simulates (p.bind left) (q.bind right) := by
  classical
  obtain ⟨first, rank, related⟩ := h
  let family (a : A) := (entries a).choose
  let next := Machine.WeakSimulation.indexed family
  have entry (a : A) :
      ∃ i, next.relates i ⟨a, (left a).entry⟩ ⟨a, (right a).entry⟩ := by
    obtain ⟨i, hi⟩ := (entries a).choose_spec
    exact ⟨⟨a, i⟩, .member hi⟩
  exact ⟨first.bind next (fun a => ⟨a, (left a).entry⟩) (fun a => ⟨a, (right a).entry⟩) entry,
    .inl rank, .first related⟩

theorem bind {p q : Lowered A} {left right : A → Lowered B}
    (h : p.MutuallySimulates q) (entries : ∀ a, (left a).MutuallySimulates (right a)) :
    (p.bind left).MutuallySimulates (q.bind right) :=
  ⟨bind_simulates h.1 (fun a => (entries a).1), bind_simulates h.2 (fun a => (entries a).2)⟩

private theorem parallel_simulates {p q : Lowered A} {l r : Lowered B}
    (h : Simulates p q) (k : Simulates l r) : Simulates (p.parallel l) (q.parallel r) := by
  obtain ⟨left, i, hi⟩ := h
  obtain ⟨right, j, hj⟩ := k
  exact ⟨left.parallel right, (i, j), hi, hj⟩

theorem parallel {p q : Lowered A} {l r : Lowered B}
    (h : p.MutuallySimulates q) (k : l.MutuallySimulates r) :
    (p.parallel l).MutuallySimulates (q.parallel r) :=
  ⟨parallel_simulates h.1 k.1, parallel_simulates h.2 k.2⟩

private theorem iterate_simulates {p q : Lowered A} {left right : A → Lowered (B ⊕ A)}
    (h : Simulates p q) (entries : ∀ a, Simulates (left a) (right a)) :
    Simulates (p.iterateMachines left) (q.iterateMachines right) := by
  classical
  obtain ⟨seed, rank, related⟩ := h
  let family (a : A) := (entries a).choose
  exact ⟨seed.iterateMachines family (fun a => (left a).entry) (fun a => (right a).entry)
    (fun a => (entries a).choose_spec), .inl rank, .first related⟩

theorem iterateMachines {p q : Lowered A} {left right : A → Lowered (B ⊕ A)}
    (h : p.MutuallySimulates q) (entries : ∀ a, (left a).MutuallySimulates (right a)) :
    (p.iterateMachines left).MutuallySimulates (q.iterateMachines right) :=
  ⟨iterate_simulates h.1 (fun a => (entries a).1),
    iterate_simulates h.2 (fun a => (entries a).2)⟩

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Contextual
