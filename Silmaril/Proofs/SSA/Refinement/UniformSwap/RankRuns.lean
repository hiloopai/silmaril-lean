module

public import Silmaril.SSA.Refinement.UniformSwap.RankRuns.Defs
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankIteration

/-!
# Unrestricted uniformity in the finer equality on runs

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC

open _root_.SSA.Designated.Ref
open Nom Pool Pool.UniformSwap SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (T : ThrModel I.toInterpretation N)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)

include he hi hw hl in
theorem MarkProofs.ranked_unif (branch : ∀ (X : Type) [Nominal A X], LocalDivergence.FiniteBranching I.Mt T.sem X) :
    (EqSem.ranked T he hi hw hl).Unif := by
  intro X Y Z _ _ _ Q J J' sc c b τ sq sj sj' cs bs ts ok trivial hs hb cmp D x p sub sx mem
  have ranked := EqSem.marks_unif T he hi hw hl sq sj sj' cs bs ts ok trivial hs hb
    (fun u z r b v m => (cmp u z r b v m).2) sub sx mem
  have H : UnifHypRev I.Mt T.sem (Machine.namesPost J) (Machine.namesPost J') sc c b τ :=
    ⟨hw, Model.mt_persAct hl hw, Model.mt_equivariant he, Model.mt_noInvent hi hw, T.sem_smul,
      fun _ _ h => monotone_namesPost _ h, fun _ _ h => monotone_namesPost _ h, cs, bs, ts,
      fun U z r h n m => Pool.UniformSwap.Proofs.weaken_exit (hs U z r h n m),
      fun U z r h n m => Pool.UniformSwap.Proofs.weaken_exit (hb U z r h n m),
      fun _ z r h => ⟨ok z r h.1, h.2⟩⟩
  have left := fun u z r v h l => (cmp u z r v h l).1.2.2.1
  have old := fun u z r v h l => (PoolRelR.poolRel (cmp u z r v h l).1).2.2.1
  have rev := LeRet.unif' H (fun u z r v h l => (cmp u z r v h l).1.2.2.2) sub sx mem
  have fin := showsFin_unifRev H old sub sx mem
  refine ⟨⟨ranked.safe, ranked.safe', ?_, rev⟩, ranked⟩
  apply (Pool.RunUniformity.forward_iff H left sub sx mem).mpr
  refine ⟨Pool.UniformSwap.Proofs.safe_univ ranked.safe, Pool.UniformSwap.Proofs.safe_univ ranked.safe',
    fin.ends, fin.covers, ?_, ?_⟩
  · intro E act U q t V o inc st _ fit endpoint
    exact LocalDivergence.transfer_divAt H.toPinned (fun u z r v h l => LeRev.toPinned (old u z r v h l))
      (branch _) (sub.trans inc) (sx.mono (Finset.coe_subset.mpr inc)) (H.hJ D U inc mem) st fit
  · intro E act U q t V o inc st token fit yes
    exact Sys.MarkRank.inf_iff.mpr fun k =>
      ranked.forward U inc k E V t o q st token fit (Sys.MarkRank.inf_iff.mp yes k)

end SSA.Designated.SC
