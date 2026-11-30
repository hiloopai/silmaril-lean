module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Defs
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness

open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes.Divergence

private theorem parallelRefines {A : Type} {p q : Lowered A} (h : p.MutuallySimulates q) :
    p.machine.ParallelRefines p.entry q.machine q.entry := by
  intro B ctx
  induction ctx with
  | hole => exact h.observations.1
  | parLeft peer entry _ ih =>
      exact ih (h.parallel (Lowered.MutuallySimulates.refl ⟨_, entry, peer⟩))
  | parRight peer entry _ ih =>
      exact ih ((Lowered.MutuallySimulates.refl ⟨_, entry, peer⟩).parallel h)

theorem parallelEquivalent {A : Type} {p q : Lowered A} (h : p.MutuallySimulates q) :
    p.machine.ParallelEquivalent p.entry q.machine q.entry :=
  ⟨parallelRefines h, parallelRefines h.symm⟩

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.CanonicalSoundness
