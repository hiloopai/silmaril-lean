module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackRun.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackInvStep.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackInvThr.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackInvEnv.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackStepOwn.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackStepOut.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackStepStop.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackThrBase.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackThrNode.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackOwn.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackEnv.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackEnvE.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackMid.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackAct.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackBind.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackPub.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackOk

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackOk.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- **The source keeps its invariants.** -/
theorem backInvOk (H : BackHyp M sem E fz own G) : BackInvOk M sem E own G Rs :=
  proof_backInvOk H

/-- **A step of the pool beside the lazy environment: the target follows.** -/
theorem backStepOk (H : BackHyp M sem E fz own G) : BackStepOk M sem E fz own G Rs bs :=
  proof_backStepOk H

/-- **A move of the lazy environment: the target follows.** -/
theorem backMoveOk (H : BackHyp M sem E fz own G) : BackMoveOk M sem E fz own G Rs bs :=
  proof_backMoveOk H

/-- **The tokens of the part shown are those that the state shows, at every state of a sequence** in
which a move comes after every index: from a middle state the next move is the quiet move to the
state after, which keeps the tokens. -/
theorem shownAt_of_seq
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs)).move (f j) true (f (j + 1))) :
    ∀ i, ShownAt M sem E G Rs (f i).1.2.2 :=
  proof_shownAt_of_seq htr hmk

/-- **The step back.**  A run of the pool beside the lazy environment with infinitely many marked moves
gives a run of the rest beside the liberal environment with infinitely many marked moves, from every
state in the relation with its first state at the list of the bindings of the run. -/
theorem back_inf (H : BackHyp M sem E fz own G)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q}
    (hInf : (sys M sem (Env.lazyOf M sem E G Rs)).Inf u)
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach u v → v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs)).Reach u v → SafeActs M v.2.1)
    (hK : Known (Env.lazyOf M sem E G Rs) u.1 u.2.1 u.2.2)
    (hI : BackInvAt M sem E own G Rs (u, ⟨∅⟩)) :
    ∃ bs : List (𝔸 × 𝔸), PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E fz bs ⟨∅⟩ u.1 u.2.1 ((Env.lazyOf M sem E G Rs).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') :=
  proof_back_inf H hInf hout hsafe hK hI

end

end SSA.V6807f849.SC.Pool
