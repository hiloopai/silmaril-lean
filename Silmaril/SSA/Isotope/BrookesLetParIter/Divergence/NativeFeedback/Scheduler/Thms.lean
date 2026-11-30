module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Codiagonal
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Naturality

/-! # Bilateral weak simulations of the codiagonal and naturality schedulers -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback

open Silmaril.Semantics.Brookes.Divergence

universe u

variable {Store : Type u} {A B C : Type}

/-- The two continue injections yield the same feedback scheduling. -/
theorem codiagonal_schedulers (seed : Pointed Store A)
    (body : A → Pointed Store ((B ⊕ A) ⊕ A)) :
    (codiagonalNested seed body).MutuallySimulates (codiagonalFlat seed body) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Codiagonal.compare seed body

/-- A final continuation can run either after the loop or inside its return branch. -/
theorem naturality_schedulers (seed : Pointed Store A)
    (body : A → Pointed Store (B ⊕ A)) (k : B → Pointed Store C) :
    (naturalityAfter seed body k).MutuallySimulates (naturalityInside seed body k) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Naturality.compare seed body k

/-- Both inclusions preserve completed open words, raw productive prefix families,
and raw silent divergence. -/
theorem Pointed.MutuallySimulates.observations {p q : Pointed Store A}
    (h : p.MutuallySimulates q) :
    p.machine.ObservationsLE p.entry q.machine q.entry ∧
      q.machine.ObservationsLE q.entry p.machine p.entry :=
  ⟨h.1.elim fun sim ranks => ranks.elim fun _ related => sim.observationsLE related,
    h.2.elim fun sim ranks => ranks.elim fun _ related => sim.observationsLE related⟩

end Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback
