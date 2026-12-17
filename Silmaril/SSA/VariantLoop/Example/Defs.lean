module

public import Silmaril.SSA.VariantLoop.Defs
public import Silmaril.SSA.UniformTotal.Example.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Defs

/-! An overlapping two-round loop for **Neel Krishnaswami**'s total SC
semantics. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section

namespace SSA.Pool.VariantLoop.Example
open Designated Designated.Ref Designated.SC Designated.SC.Std Nom
open TotalBounds.Example (T K holding before after)

/-- Feedback and the phase after feedback. Both arguments are name-free. -/
abbrev Phase : SSA.Std.sigD16.LTy := .prod K K
abbrev beginPhase : (model ℕ).lab Phase := Sum.inl ()
abbrev endPhase : (model ℕ).lab Phase := Sum.inr ()

/-- The second obligation already includes level zero, at a different ceiling. -/
abbrev higher := Obs.obs 2 {0}

/-- Both ceilings require the held level on return. -/
def goal (ℓ : ℕ) : PostL T K :=
  fun _ => {q | q = holding ℓ after ∨ q = holding ℓ higher}

/-- At entry, bound one suffices for the higher ceiling. Bound two
also covers the lower ceiling with an empty initial lockset. -/
def slice (ℓ n : ℕ) : PostL T Phase :=
  Sum.elim (fun _ => {q | (1 ≤ n ∧ q = holding ℓ higher) ∨ (2 ≤ n ∧ q = holding ℓ before)})
    (fun _ => goal ℓ ())

/-- One feedback and then an exit. The lower tree does no lock operations. -/
def step : (model ℕ).lab Phase → T.Tr ((model ℕ).lab (.prod K Phase)) :=
  Sum.elim (fun _ => Tree.ret (.inr endPhase)) (fun _ => Tree.ret (.inl ()))

/-- With the larger bound, release and reacquire the entire level-zero
lock on the first round. The second round simply exits. -/
def upper (ℓ n : ℕ) : (model ℕ).lab Phase → T.Tr ((model ℕ).lab (.prod K Phase)) :=
  Sum.elim (fun _ => if 2 ≤ n then releaseN ℓ (acquireN ℓ (step beginPhase)) else step beginPhase)
    (fun _ => step endPhase)

def plan (ℓ : ℕ) : Plan T K Phase ℕ := countdown (upper ℓ)

end SSA.Pool.VariantLoop.Example
