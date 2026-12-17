module

public import Silmaril.SSA.Refinement.UniformSwap.RankDerivation.Defs

/-!
# Instantiating Krishnaswami’s induction on the revised equations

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

namespace Proofs

theorem ranked_std (laws : R true .law → (rankedEq A).SatRun (effSem A) (eff A) (ax A) true)
    (det : R true .det → (rankedEq A).DetSound (effSem A))
    {j : CJudg (thr A) (eff A)} (hd : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    j.Sem ((teqEq A).pick (rankedEq A)) (effSem A) := by
  have u : ∀ b, ((teqEq A).pick (rankedEq A) b).Unif := by
    rintro (_ | _)
    · exact unif_teqEq
    · exact EqSem.ranked_unif _ _ _ _ _ finiteBranching
  refine hd.sound _ equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff A) (eff_actValid A))
    ?_ (fun _ => keepsEff_teqEq) ?_ (fun b _ => u b) (fun b _ => EqSem.Unif.unifN (u b))
  · rintro (_ | _) h
    · exact sat_teqEq_inner
    · exact laws h
  · rintro (_ | _) h
    · exact detSound_teqEq
    · exact det h

theorem sound_ranked (laws : R true .law → (rankedEq A).SatRun (effSem A) (eff A) (ax A) true)
    (det : R true .det → (rankedEq A).DetSound (effSem A)) : Sound A R := by
  intro j d
  have hold := ranked_std laws det d
  cases j with
  | eqLab b L t s M =>
    cases b with
    | false => exact CEq.sound_std_inner (j := .lab _ _ _ _) d
    | true => exact fun γ x p h u v w => (hold γ x p h u v w).1
  | eqReg b L t s M =>
    cases b with
    | false => exact CEq.sound_std_inner (j := .reg _ _ _ _) d
    | true => exact fun γ p h u v w => (hold γ p h u v w).1
  | _ => exact hold

end Proofs

end SSA.RunOrder.SC.Std
