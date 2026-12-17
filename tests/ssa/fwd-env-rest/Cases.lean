module

import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thms

/-!
Independent clients of Neel Krishnaswami’s forward simulation at f0941925.
See `docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md` and `NOTICES/KrishnaswamiSSA`.
-/

namespace SSA.Vf0941925.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V0ec8184a.SC.Pool (fwdMoveThrOk_of)
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
  (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
  (own : W → Finset 𝔸) (G : Finset 𝔸)
  (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
  (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)

/-- Insert both proofs into Krishnaswami's nine-way split. -/
theorem remainingSeven
    (hNewlock : SSA.V0ec8184a.SC.Pool.FwdThrNewlockOk M sem E fz own G Rs F τz d Jr)
    (hStop : SSA.V0ec8184a.SC.Pool.FwdThrStopOk M sem E fz own G Rs F τz d Jr)
    (hJoin : SSA.V0ec8184a.SC.Pool.FwdThrJoinOk M sem E fz own G Rs F τz d Jr)
    (hDetach : SSA.V0ec8184a.SC.Pool.FwdThrDetachOk M sem E fz own G Rs F τz d Jr)
    (hAcquire : SSA.V0ec8184a.SC.Pool.FwdThrAcquireOk M sem E fz own G Rs F τz d Jr)
    (hRelease : SSA.V0ec8184a.SC.Pool.FwdThrReleaseOk M sem E fz own G Rs F τz d Jr)
    (hDestroy : SSA.V0ec8184a.SC.Pool.FwdThrDestroyOk M sem E fz own G Rs F τz d Jr)
    : SSA.V0ec8184a.SC.Pool.FwdMoveThrOk M sem E fz own G Rs F τz d Jr := by
  have hb : SSA.V0ec8184a.SC.Pool.FwdThrBaseOk M sem E fz own G Rs F τz d Jr :=
    fwdThrBaseOk E fz own G Rs F τz d Jr
  have hf : SSA.V0ec8184a.SC.Pool.FwdThrForkOk M sem E fz own G Rs F τz d Jr :=
    fwdThrForkOk E fz own G Rs F τz d Jr
  fail_if_success exact fwdMoveThrOk_of hb hf
  exact fwdMoveThrOk_of hb hf hNewlock hStop hJoin hDetach hAcquire hRelease hDestroy

/-- The product-changing and node hypotheses are separate. -/
theorem environment
    (hQ : FeeAfterQuietOk M sem E fz own G Rs F τz d Jr)
    (hN : FeeAfterNodeOk M sem E fz own G Rs F τz d Jr) :
    SSA.V0ec8184a.SC.Pool.FwdEnvERestOk M sem E fz own G Rs F τz d Jr := by
  fail_if_success exact fwdEnvERestOk E fz own G Rs F τz d Jr hQ
  fail_if_success exact fwdEnvERestOk E fz own G Rs F τz d Jr hN hQ
  exact fwdEnvERestOk E fz own G Rs F τz d Jr hQ hN

/-- The unchanged-free case alone cannot be passed as the aggregate. -/
theorem oldThreads
    (hM : FwdEnvOldMakeOk M sem E fz own G Rs F τz d Jr)
    (hA : FwdEnvOldAfterOk M sem E fz own G Rs F τz d Jr) :
    SSA.V0ec8184a.SC.Pool.FwdEnvOldOk M sem E fz own G Rs F τz d Jr := by
  fail_if_success exact fwdEnvOldOk E fz own G Rs F τz d Jr hA
  fail_if_success exact fwdEnvOldOk E fz own G Rs F τz d Jr hM
  exact fwdEnvOldOk E fz own G Rs F τz d Jr hM hA

end SSA.Vf0941925.SC.Pool.Examples
