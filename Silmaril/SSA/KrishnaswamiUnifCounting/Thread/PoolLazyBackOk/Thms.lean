module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackRun.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackInvStep.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackInvThr.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackInvEnv.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackStepOwn.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackStepOut.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackStepStop.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackThrBase.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackThrNode.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackOwn.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackEnv.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackEnvE.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackMid.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackAct.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackBind.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackPub.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackOk

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackOk.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- **The source keeps its invariants.** -/
theorem backInvOk (H : BackHyp M sem E fz own G) : BackInvOk M sem E own G Rs F :=
  proof_backInvOk H

/-- **A step of the pool beside the lazy environment: the target follows.** -/
theorem backStepOk (H : BackHyp M sem E fz own G) : BackStepOk M sem E fz own G Rs F bs :=
  proof_backStepOk H

/-- **A move of the lazy environment: the target follows.** -/
theorem backMoveOk (H : BackHyp M sem E fz own G) : BackMoveOk M sem E fz own G Rs F bs :=
  proof_backMoveOk H

/-- **The tokens of the part shown are those that the state shows, at every state of a sequence** in
which a move comes after every index: from a middle state the next move is the quiet move to the
state after, which keeps the tokens. -/
theorem shownAt_of_seq
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs F)).move (f j) true (f (j + 1))) :
    ∀ i, ShownAt M sem E G Rs F (f i).1.2.2 :=
  proof_shownAt_of_seq htr hmk

/-- **The step back.**  A run of the pool beside the lazy environment with infinitely many marked moves
gives a run of the rest beside the liberal environment with infinitely many marked moves, from every
state in the relation with its first state at the list of the bindings of the run.  At the marking
`False`. -/
theorem back_inf (H : BackHyp M sem E fz own G)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs fun _ => False).Q}
    (hInf : (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Inf u)
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach u v →
      v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach u v →
      SafeActs M v.2.1)
    (hK : @Known 𝔸 _ _ S W _ Fml _ Z _ _ _ (Env.lazyOf M sem E G Rs fun _ => False)
      (Env.lazyOfMulAction M sem E G Rs fun _ => False) u.1 u.2.1 u.2.2)
    (hI : BackInvAt M sem E own G Rs (fun _ => False) (u, ⟨∅⟩)) :
    ∃ bs : List (𝔸 × 𝔸), PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E (fun _ => False) fz bs ⟨∅⟩ u.1 u.2.1
          ((Env.lazyOf M sem E G Rs fun _ => False).part u.2.2) (lzOf u.2.2) D' σ' x' →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') :=
  proof_back_inf H hInf hout hsafe hK hI

/-- **The step back, with the steps counted.**  A run of the pool beside the lazy environment marked
at `F` in which after every index there is a step of the pool or a marked move, such that the state of
`E` is in `F` at every state that it reaches: from every state in the relation with its first state at
the list of the bindings of the run, the rest beside the liberal environment marked at `F` has a run
in which after every index there is a step or a marked move.  Beside the hypotheses of `back_inf`, the
tokens of the part shown are those that the state shows at every state reached (`ShownAt`): it says
something only at the middle state of a binding, and a run of `live` may stay at a middle state with
steps of the pool only, where no quiet move comes to give it (`shownAt_of_seq`). -/
theorem back_live (H : BackHyp M sem E fz own G) {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hF : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → F (lzOf v.2.2).env.env)
    (hL : (V6807f849.Sys.live (sys M sem (Env.lazyOf M sem E G Rs F))).Inf u)
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → SafeActs M v.2.1)
    (hsh : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → ShownAt M sem E G Rs F v.2.2)
    (hK : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2)
    (hI : BackInvAt M sem E own G Rs F (u, ⟨∅⟩)) :
    ∃ bs : List (𝔸 × 𝔸), PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F fz bs ⟨∅⟩ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        (V6807f849.Sys.live (sys M sem (SSA.SC.Pool.Env.liberal M sem E F))).Inf (D', σ', x') :=
  proof_back_live H hF hL hout hsafe hsh hK hI

end

end SSA.V710257e1.SC.Pool
