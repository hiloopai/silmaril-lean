module

import Silmaril.SSA.KrishnaswamiForwardStep.Thms
import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwdCont.Thms
import Silmaril.SSA.KrishnaswamiForwardGuard.Thms
import Silmaril.SSA.KrishnaswamiForwardChain.Thms

/-! Typed clients of Neel Krishnaswami's SC forward laws at 15c66f83.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V15c66f83.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Ve2a996fe.SC.Pool (FwdStepOk FwdMoveOk fwdMoveOk_of fwdMoveContOk)
open scoped ProdAlg

universe u

variable {𝔸 W Fml Y Z Zr : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
  {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

/-- The ten cases discharge the edition with the free-copy observer.
Changing the relation changes the type of the obligation. -/
theorem roundStep : FwdStepOk M sem E fz own G Rs F τz d Jr := by
  have h := fwdStepOk (M := M) (sem := sem) E fz own G Rs F τz d Jr
  fail_if_success have _ : SSA.V79f482db.SC.Pool.FwdStepOk M sem E fz own G Rs F τz d Jr := h
  fail_if_success have _ : SSA.Ve0e5f17e.SC.Pool.FwdStepOk M sem E fz own G Rs F τz d Jr := h
  fail_if_success have _ : SSA.Vc44d1a9d.SC.Pool.FwdStepOk M sem E fz own G Rs F τz d Jr := h
  exact h

/-- In this relation a fresh fork or lock name cannot be in the permanent
set. The older missing-name objection does not refute either rest case. -/
theorem madeOutsideG {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : SSA.V4648594c.SC.Pool.BkGh 𝔸}
    {x : SSA.V2a3fbcd1.SC.Pool.LzSt 𝔸 S W Fml Y (SSA.SC.Pool.LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (SSA.Vc314fd3e.SC.Pool.Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (SSA.Ve2a996fe.SC.Pool.Env.lazyOf M sem E G Rs F).Q}
    (hat : SSA.Ve2a996fe.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l)
    {B : Finset 𝔸} {w : W} (fresh : Disjoint B (r.1 ∪ supp w)) : Disjoint B G :=
  fresh.mono_right (hat.gKnown.trans Finset.subset_union_left)

/-- Compose the author's splits with the proved continuation. All eleven
remaining obligations are explicit. -/
theorem moves
    (old : FwdEnvOldOk M sem E fz own G Rs F τz d Jr)
    (rest : FwdEnvERestOk M sem E fz own G Rs F τz d Jr)
    (base : FwdThrBaseOk M sem E fz own G Rs F τz d Jr)
    (fork : FwdThrForkOk M sem E fz own G Rs F τz d Jr)
    (newlock : FwdThrNewlockOk M sem E fz own G Rs F τz d Jr)
    (stop : FwdThrStopOk M sem E fz own G Rs F τz d Jr)
    (join : FwdThrJoinOk M sem E fz own G Rs F τz d Jr)
    (detach : FwdThrDetachOk M sem E fz own G Rs F τz d Jr)
    (acquire : FwdThrAcquireOk M sem E fz own G Rs F τz d Jr)
    (release : FwdThrReleaseOk M sem E fz own G Rs F τz d Jr)
    (destroy : FwdThrDestroyOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveOk M sem E fz own G Rs F τz d Jr :=
  fwdMoveOk_of (fwdMoveEnvOk_of E fz own G Rs F τz d Jr old rest)
    (fwdMoveThrOk_of base fork newlock stop join detach acquire release destroy)
    (fwdMoveContOk E fz own G Rs F τz d Jr)

end SSA.V15c66f83.SC.Pool.Clients
