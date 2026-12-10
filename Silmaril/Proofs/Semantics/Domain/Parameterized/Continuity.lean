module

public import Silmaril.Semantics.Domain.Parameterized.Defs
public import Mathlib.Order.ScottContinuity

public section

namespace Silmaril.Proofs.Semantics.Domain.Parameterized

open Silmaril.Semantics.Domain.Parameterized

theorem scottContinuous_lfp {P D : Type*} [Preorder P] [CompleteLattice D]
    (F : P × D →o D) (hc : ScottContinuous F) : ScottContinuous (lfp F) := by
  intro s hne hdir p hp
  let graph := OrderHom.id.prod (lfp F)
  let y := sSup (lfp F '' s)
  -- The graph above s is directed, with supremum (p, y).
  have hlub : IsLUB (graph '' s) (p, y) := by
    constructor
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨hp.1 hq, le_sSup ⟨q, hq, rfl⟩⟩
    · intro b hb
      refine ⟨hp.2 (fun q hq => (hb ⟨q, hq, rfl⟩).1), sSup_le ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact (hb ⟨q, hq, rfl⟩).2
  have hF := hc (hne.image graph) (hdir.mono_comp graph.monotone) hlub
  -- Unfolding is the second projection on this graph, so y is pre-fixed at p.
  have hpre : F (p, y) ≤ y := by
    apply hF.2
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact (OrderHom.curry F q).map_lfp.le.trans (le_sSup ⟨q, hq, rfl⟩)
  constructor
  · rintro _ ⟨q, hq, rfl⟩
    exact (lfp F).monotone (hp.1 hq)
  · exact fun _ hb => ((OrderHom.curry F p).lfp_le hpre).trans (sSup_le hb)

end Silmaril.Proofs.Semantics.Domain.Parameterized
