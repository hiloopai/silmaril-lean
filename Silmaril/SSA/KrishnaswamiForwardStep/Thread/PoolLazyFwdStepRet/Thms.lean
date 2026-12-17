module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepHeap.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepRet

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepRet.lean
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
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The invariants of the way back are kept by a step `ret` of the pool**, whatever its outbox:
the thread leaves the pool, its result goes to the outbox, and the table and the run tokens stay. -/
theorem backInv_ret (hW : NomSepAlg.W1 𝔸 W) {Q : Type u} [MulAction (FinPerm 𝔸) Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸} {gh : BkGh 𝔸} {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {t : 𝔸} {v : Z} {p : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) (hDD : D ⊆ D')
    (ht : σ.pool.val t = some (Tree.ret v, p)) :
    BackInv sem own G gh D' ((σ.dropThr t).putOut t v p) x gL gE :=
  proof_backInv_ret hW hI hDD ht

/-- **The case `ret` of `FwdStepOk`**: the lazy pool has the same step, with the result read by
`τz`; the renaming and the ghost stay. -/
theorem fwdStep_ret (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdStepCase M sem E fz own G Rs F τz d Jr TreeIsRet :=
  proof_fwdStep_ret E fz own G Rs F τz d Jr

end

end SSA.V15c66f83.SC.Pool
