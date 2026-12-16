module

public import Silmaril.SSA.RAMovingFrame.Thms

/-!
# Join followed by divergence

New Silmaril example for Neel Krishnaswami's *ssa-v2*, parallel §9.5(g),
on his unchanged RA signature. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.RAOrder.Global

/-- Retain the first view, consume the second and diverge. -/
noncomputable abbrev joinBot {A V : Type} (τ ρ : A) : Tree (raSig A V).R Unit :=
  Silmaril.SSA.RAMovingFrame.joinThen τ ρ ⊥

end SSA.RAOrder.Global
