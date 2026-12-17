module

public import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBack.Thms
public import Silmaril.SSA.KrishnaswamiUnifPrefix.Run.SysSeqReach.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBackRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackRun.lean
   Revision 4648594c6300d96144a76f874f32d20dd76526cc. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V4648594c.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
/-- **A run with infinitely many marked moves is a run of the system with the ghost**, from any
ghost. -/
theorem Sys.Inf.bk {M : Machine 𝔸 S W} {L : SSA.Pool.Env 𝔸 W Fml Z}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q} (h : (sys M sem L).Inf u) (gh : BkGh 𝔸) :
    (bkSys M sem L).Inf (u, gh) :=
  Sys.Inf.proof_bk h gh

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- **The invariants of the source at every state of a sequence**, from what is to be shown of one
transition. -/
theorem backInv_of_seq (hI : BackInvOk M sem E own G Rs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty)
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (h0 : BackInvAt M sem E own G Rs (f 0)) : ∀ i, BackInvAt M sem E own G Rs (f i) :=
  proof_backInv_of_seq hI htr hout hK h0

/-- **The run of the target, from what is shown of one transition.**  A sequence of states of the pool
beside the lazy environment, with the ghost, with infinitely many marked moves; no state has a
result; the actions are safe; at each state the bindings to come are known, the names are known, and
the invariants of the source hold.  From a state of the target in the relation with the first, the
rest beside the liberal environment has a run with infinitely many marked moves. -/
theorem back_inf_of (hS : BackStepOk M sem E fz own G Rs bs)
    (hM : BackMoveOk M sem E fz own G Rs bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E fz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') :=
  proof_back_inf_of hS hM htr hmk hout hsafe hpr hK hInv h0

end SSA.V4648594c.SC.Pool
