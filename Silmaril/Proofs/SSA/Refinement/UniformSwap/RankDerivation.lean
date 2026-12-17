module

public import Silmaril.SSA.Refinement.UniformSwap.RankDerivation.Defs
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankDet
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankHeap
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankInner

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

theorem ranked_laws : (rankedEq A).SatRun (effSem A) (eff A) (ax A) true := by
  have inner : (EqSem.marks (thr A) equivariantD16 noInventD16 Heap.w1 localActD16).SatRun
      (effSem A) (eff A) (ax A) false :=
    MarkProofs.inner (thr A) equivariantD16 noInventD16 Heap.w1 localActD16
      finiteBranching not_blocked (eff A) (ax A) (fun h => returns_ax h)
  have outer : (EqSem.marks (thr A) equivariantD16 noInventD16 Heap.w1 localActD16).SatRun
      (effSem A) (eff A) (ax A) true :=
    MarkProofs.threads (thr A) equivariantD16 noInventD16 Heap.w1 localActD16 finiteBranching inner
  intro Γ ξ l L a b pre law v w γ q mem D sd hp
  exact ⟨sat_poolEq_proved law v w γ q mem D sd hp, outer law v w γ q mem D sd hp⟩

theorem ranked_det : (rankedEq A).DetSound (effSem A) :=
  MarkProofs.det (thr A) equivariantD16 noInventD16 Heap.w1 localActD16 not_blocked

theorem ranked_std
    {j : CJudg (thr A) (eff A)} (hd : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    j.Sem ((teqEq A).pick (rankedEq A)) (effSem A) := by
  have u : ∀ b, ((teqEq A).pick (rankedEq A) b).Unif := by
    rintro (_ | _)
    · exact unif_teqEq
    · exact EqSem.ranked_unif _ _ _ _ _ finiteBranching
  refine hd.sound _ equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff A) (eff_actValid A))
    ?_ (fun _ => keepsEff_teqEq) ?_ (fun b _ => u b) (fun b _ => EqSem.Unif.unifN (u b))
  · rintro (_ | _) _
    · exact sat_teqEq_inner
    · exact ranked_laws
  · rintro (_ | _) _
    · exact detSound_teqEq
    · exact ranked_det

theorem sound_runs : Sound A R := by
  intro j d
  have hold := ranked_std d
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

theorem noRankDrop_of_derivation {Γ : Ctx sigD16} {ξ : Comp Γ} {l m : sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {M : LTyR (thr A).parts Γ m} {u v : CTm (thr A) Γ ξ l (.lab m)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqLab true L u v M)) :
    NoRankDrop M u v := by
  intro γ x p mem D env E act V i o q start fit a b _
  have h := (ranked_std d γ x p mem D env start.part).2
  exact (Sys.MarkRank.below_iff_rank a b).mp fun test =>
    h.forward D subset_rfl test E V i o q start (stopOk_empty _) fit

end Proofs

end SSA.RunOrder.SC.Std
