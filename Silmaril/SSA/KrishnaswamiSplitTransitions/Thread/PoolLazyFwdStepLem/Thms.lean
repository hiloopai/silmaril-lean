module

public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepLem.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdStepLem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepLem.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **`FwdStepOk` from its cases**, one for each form of the tree of the thread that steps. -/
theorem fwdStepOk_of_cases {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hRet : FwdStepCase M sem E fz own G Rs F τz d Jr TreeIsRet)
    (hAct : FwdStepCase M sem E fz own G Rs F τz d Jr TreeIsAct)
    (hFork : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .fork))
    (hStop : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .stop))
    (hJoin : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .join))
    (hDetach : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .detach))
    (hNew : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .newlock))
    (hAcq : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .acquire))
    (hRel : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .release))
    (hDes : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .destroy)) :
    FwdStepOk M sem E fz own G Rs F τz d Jr :=
  proof_fwdStepOk_of_cases hRet hAct hFork hStop hJoin hDetach hNew hAcq hRel hDes

end

end SSA.Vf590ad4c.SC.Pool
