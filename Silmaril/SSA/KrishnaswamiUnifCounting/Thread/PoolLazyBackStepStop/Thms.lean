module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackShared.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackStepStop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackStepStop.lean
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

/-- **Case 1c: a `stop` of a thread of the pool.**  A thread of `Pc`: the target is `LbThr.own`, with
`Step.stop` or `Step.stopRest`.  A thread outside `Pc`: `LbThr.out` with the label `stop`, and the label on
the table of the target, `EAct.stop` or `EAct.gone`.  A thread outside `Pc` that the table has not: by the
clause `libPrivThr`, its id is no entry that the old threads made. -/
theorem back_step_stop (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs F).Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml}
    (hstop : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    BackStepAt M sem E fz own G Rs F bs gh D σ q z t B N σ₁ :=
  proof_back_step_stop H hstop

end

end SSA.V710257e1.SC.Pool
