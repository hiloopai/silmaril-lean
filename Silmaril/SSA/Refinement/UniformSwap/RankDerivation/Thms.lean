module

public import Silmaril.SSA.Refinement.UniformSwap.RankDerivation.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankDerivation

/-!
# Reducing standard-heap soundness to the primitive region rules

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RunOrder.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.SC _root_.SSA.Designated.SC.Std
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open _root_.SSA.Designated.Ref.UniformSwap
open Nom Pool SepAlg Pool.PoolTraces.History
open scoped Pointwise ProdAlg

open _root_.SSA.Designated.Ref.RunUniformity

variable {A : Type} [DecidableEq A] [Infinite A] {R : Bool → CRuleD16 → Prop}

/-- Unrestricted feedback holds on the revised runs with marked tests. -/
theorem ranked_unif : (rankedEq A).Unif :=
  EqSem.ranked_unif _ _ _ _ _ finiteBranching

/-- Prove every outer equation in the stronger model. Use the author's
inner equality for effect replacement. No premises on any label rule. -/
theorem ranked_std (laws : R true .law → (rankedEq A).SatRun (effSem A) (eff A) (ax A) true)
    (det : R true .det → (rankedEq A).DetSound (effSem A))
    {j : CJudg (thr A) (eff A)} (hd : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    j.Sem ((teqEq A).pick (rankedEq A)) (effSem A) :=
  Proofs.ranked_std laws det hd

theorem sound_ranked (laws : R true .law → (rankedEq A).SatRun (effSem A) (eff A) (ax A) true)
    (det : R true .det → (rankedEq A).DetSound (effSem A)) : Sound A R :=
  Proofs.sound_ranked laws det

/-- Transfer uniform bounds on finite demands for every original
derivable square once the primitive region rules preserve the tests. -/
theorem transfer_ranked (laws : R true .law → (rankedEq A).SatRun (effSem A) (eff A) (ax A) true)
    (det : R true .det → (rankedEq A).DetSound (effSem A)) (x : OuterSquare A R) :
    Transfers x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) :=
  sound_iff_budgets.mp (sound_ranked laws det) x

end SSA.RunOrder.SC.Std
