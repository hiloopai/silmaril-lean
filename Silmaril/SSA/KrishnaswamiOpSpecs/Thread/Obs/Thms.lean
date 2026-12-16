module

public import Silmaril.SSA.Krishnaswami.Thread.Obs.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Run.Support.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/Obs.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Obs

/-- A token is itself with some lockset. -/
theorem exists_lockset (o : Obs) : ∃ O, o.set O = o := by
  cases o with
  | none => exact ⟨∅, rfl⟩
  | obs m O => exact ⟨O, rfl⟩

end Obs

end SSA
