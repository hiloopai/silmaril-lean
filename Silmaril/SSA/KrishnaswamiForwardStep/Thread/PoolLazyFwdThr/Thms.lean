module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdThr.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdThr

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThr.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **`FwdMoveThrOk` from its kinds.** -/
theorem fwdMoveThrOk_of {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hBase : FwdThrBaseOk M sem E fz own G Rs F τz d Jr)
    (hFork : FwdThrForkOk M sem E fz own G Rs F τz d Jr)
    (hNew : FwdThrNewlockOk M sem E fz own G Rs F τz d Jr)
    (hStop : FwdThrStopOk M sem E fz own G Rs F τz d Jr)
    (hJoin : FwdThrJoinOk M sem E fz own G Rs F τz d Jr)
    (hDet : FwdThrDetachOk M sem E fz own G Rs F τz d Jr)
    (hAcq : FwdThrAcquireOk M sem E fz own G Rs F τz d Jr)
    (hRel : FwdThrReleaseOk M sem E fz own G Rs F τz d Jr)
    (hDes : FwdThrDestroyOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveThrOk M sem E fz own G Rs F τz d Jr :=
  proof_fwdMoveThrOk_of hBase hFork hNew hStop hJoin hDet hAcq hRel hDes

end

end SSA.V15c66f83.SC.Pool
