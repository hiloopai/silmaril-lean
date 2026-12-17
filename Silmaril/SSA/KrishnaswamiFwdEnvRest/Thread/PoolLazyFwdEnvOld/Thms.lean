module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOld.Defs
public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOldB.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOld

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvOld.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vf0941925.SC.Pool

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

/-- **(S3), a step of an old thread**, from its cases: before the result of the round is taken, a
step that makes no stand-in is `feo_start`; the two other cases are hypotheses (not proved). -/
theorem fwdEnvOldOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hMk : FwdEnvOldMakeOk M sem E fz own G Rs F τz d Jr)
    (hAf : FwdEnvOldAfterOk M sem E fz own G Rs F τz d Jr) :
    SSA.V0ec8184a.SC.Pool.FwdEnvOldOk M sem E fz own G Rs F τz d Jr :=
  proof_fwdEnvOldOk E fz own G Rs F τz d Jr hMk hAf

end SSA.Vf0941925.SC.Pool
