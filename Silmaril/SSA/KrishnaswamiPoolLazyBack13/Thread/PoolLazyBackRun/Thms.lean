module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBack.Thms
public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBackRun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackRun.lean
   Revision 35c1ddb8d54016a819c931eaf954b576c48e3f1d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Sys.Inf
export _root_.SSA.V2a3fbcd1.SC.Pool.Sys.Inf (bk)
end Sys.Inf

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- **The run of the target, from what is shown of one transition.**  A sequence of states of the pool
beside the lazy environment, with the ghost, with infinitely many marked moves; no state has a
result; the actions are safe; the bindings to come are known at each state, and the names are known
at each state.  From a state of the
target in the relation with the first, the rest beside the liberal environment has a run with
infinitely many marked moves. -/
theorem back_inf_of (hS : BackStepOk M sem E fz own G Rs bs)
    (hM : BackMoveOk M sem E fz own G Rs bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBack M sem E fz own G bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') :=
  proof_back_inf_of hS hM htr hmk hout hsafe hpr hK h0

end SSA.V35c1ddb8.SC.Pool
