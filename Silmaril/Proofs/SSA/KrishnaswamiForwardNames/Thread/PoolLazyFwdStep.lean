module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdStep.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdStepRet.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdStepRel.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdStepDetach.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdStepAcq.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdStepDes.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdStepJoin.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdStepStop.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdStepNew.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdStepFork.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdStepAct.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStep.lean
   Revision 086d6bf5475828856f8feeec52f913435c46d3e7. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V086d6bf5.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdStepOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdStepOk M sem E fz own G Rs F τz d Jr :=
  fwdStepOk_of_cases (fwdStep_ret E fz own G Rs F τz d Jr) (fwdStep_act E fz own G Rs F τz d Jr)
    (fwdStep_fork E fz own G Rs F τz d Jr)
    (fwdStep_stop E fz own G Rs F τz d Jr) (fwdStep_join E fz own G Rs F τz d Jr)
    (fwdStep_detach E fz own G Rs F τz d Jr) (fwdStep_newlock E fz own G Rs F τz d Jr)
    (fwdStep_acquire E fz own G Rs F τz d Jr)
    (fwdStep_rel E fz own G Rs F τz d Jr) (fwdStep_destroy E fz own G Rs F τz d Jr)

end SSA.V086d6bf5.SC.Pool
