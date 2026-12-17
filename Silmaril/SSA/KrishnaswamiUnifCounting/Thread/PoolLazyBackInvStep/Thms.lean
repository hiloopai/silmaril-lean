module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackShared.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackInvStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackInvStep.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

open _root_.SSA.SC.Pool (tk tk_join tk_hdl tk_cell tk_runTok tk_emp tk_eq_of_snd tk_subset_left tk_subset_right tk_subset_supp tk_subset_supp_part)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- **A step of a thread of the pool keeps the invariants of the source.** -/
theorem backInv_step (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs F).Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    (hI : BackInvAt M sem E own G Rs F ((D, σ, q), gh))
    (hK : Known (Env.lazyOf M sem E G Rs F) D σ q) (hsafe : SafeActs M σ)
    (hsh : ShownAt M sem E G Rs F q)
    (hfit : FitsAt sem σ ((Env.lazyOf M sem E G Rs F).part q) z)
    (hst : Step M sem σ ((Env.lazyOf M sem E G Rs F).part q) t B N σ₁)
    (hd : Disjoint B (D ∪ supp z.1)) (hout : σ.out = FMap.empty) (hout₁ : σ₁.out = FMap.empty) :
    BackInvAt M sem E own G Rs F ((D ∪ N ∪ supp z.1, σ₁, q),
      gh.made ((σ₁.lk.dom ∪ σ₁.th.dom) \ (σ.lk.dom ∪ σ.th.dom))) :=
  proof_backInv_step H hI hK hsafe hsh hfit hst hd hout hout₁

end

end SSA.V710257e1.SC.Pool
