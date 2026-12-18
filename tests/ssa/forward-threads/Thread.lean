module

import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.Thms

/-! Independent Silmaril client of Neel Krishnaswami's forward simulation proofs.
See NOTICES/KrishnaswamiSSA. -/

universe u

namespace SSA.V13afee2b.SC.Pool.ForwardClients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.V96c4f21a.SC.Pool (FwdMoveThrOk fwdMoveThrOk_of fwdThrBaseOk fwdThrForkOk)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

/-- Discharge the nine rest-thread cases using exactly the remaining twelve premises. -/
theorem threadMoves
    (gap : FtsGapOk M sem E fz own G Rs F τz d Jr)
    (joinOut : FtjOutOk M sem E fz own G Rs F τz d Jr)
    (joinBind : FtjBindOk M sem E fz own G Rs F τz d Jr)
    (acqCopy : FtaCopyOk M sem E fz own G Rs F τz d Jr)
    (acqOut : FtaOutOk M sem E fz own G Rs F τz d Jr)
    (acqBind : FtaBindOk M sem E fz own G Rs F τz d Jr)
    (copyDirty : FtrCopyDirtyOk M sem E fz own G Rs F τz d Jr)
    (relOut : FtrOutOk M sem E fz own G Rs F τz d Jr)
    (flush : FtrFlushOk M sem E fz own G Rs F τz d Jr)
    (privTok : FtrPrivTkOk M sem E fz own G Rs F τz d Jr)
    (desOut : FtyOutOk M sem E fz own G Rs F τz d Jr)
    (desBind : FtyBindOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveThrOk M sem E fz own G Rs F τz d Jr :=
  fwdMoveThrOk_of
    (fwdThrBaseOk E fz own G Rs F τz d Jr)
    (fwdThrForkOk E fz own G Rs F τz d Jr)
    (fwdThrNewlockOk E fz own G Rs F τz d Jr)
    (fwdThrStopOk E fz own G Rs F τz d Jr gap)
    (fwdThrJoinOk E fz own G Rs F τz d Jr joinOut joinBind)
    (fwdThrDetachOk E fz own G Rs F τz d Jr)
    (fwdThrAcquireOk E fz own G Rs F τz d Jr acqCopy acqOut acqBind)
    (fwdThrReleaseOk E fz own G Rs F τz d Jr copyDirty relOut flush privTok)
    (fwdThrDestroyOk E fz own G Rs F τz d Jr desOut desBind)

end SSA.V13afee2b.SC.Pool.ForwardClients
