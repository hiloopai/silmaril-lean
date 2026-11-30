module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Thms
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity

open Silmaril.Semantics.Brookes.Divergence

universe u v x r

variable {Store : Type u} {A : Type v} {X Y : Type x}
  {p : Machine Store X A} {q : Machine Store Y A}

theorem parallelRefines (sim : p.WeakSimulation.{u,v,x,x,r} q) {rank x y}
    (h : sim.relates rank x y) : p.ParallelRefines x q y := by
  intro C ctx
  induction ctx generalizing X Y with
  | hole => exact sim.observationsLE h
  | parLeft peer entry outer ih =>
    exact ih (sim.parallel (.refl peer)) (rank := (rank, PUnit.unit)) ⟨h, rfl⟩
  | parRight peer entry outer ih =>
    exact ih ((Machine.WeakSimulation.refl peer).parallel sim) (rank := (PUnit.unit, rank)) ⟨rfl, h⟩

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity
