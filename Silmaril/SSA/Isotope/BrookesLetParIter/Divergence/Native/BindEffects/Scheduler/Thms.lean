module

public import Silmaril.Semantics.Brookes.Divergence.Composition.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects.Scheduler

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native.BindEffects

open Silmaril.Semantics.Brookes.Divergence

universe u v w y

/-- Sequencing from an immediate return adds one silent dispatch into the
selected machine. Both simulations match its steps at every store. -/
theorem compare_returning_bind {Store : Type u} {A : Type v} {B : Type w} {Y : A → Type y}
    (family : (a : A) → Machine Store (Y a) B) (entry : (a : A) → Y a) (a : A) :
    let p := (Machine.returning a).bind (Machine.indexed family) (fun b => ⟨b, entry b⟩)
    (∃ sim : Machine.WeakSimulation.{u, w, max v y, y, 0} p (family a),
      ∃ rank, sim.relates rank (.inl ()) (entry a)) ∧
    (∃ sim : Machine.WeakSimulation.{u, w, y, max v y, 0} (family a) p,
      ∃ rank, sim.relates rank (entry a) (.inl ())) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects.compare_returning_bind family entry a

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native.BindEffects
