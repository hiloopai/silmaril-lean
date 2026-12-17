module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackThrNode

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackThrNode.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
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

/-- **Cases 2b, 2c: a step of a thread of the rest by `out` that is not an action of the model.** -/
theorem back_thr_out_node (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₁' : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀) (hbs : BStep M sem y.pool s B N l₀ σ₂') (hmade : l₀.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀ = .node (.release ℓ r) → y.pool.lk.val ℓ = none)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀ = .node (.stop a p) → stripTok y.priv p = p)
    (hprod : BigJoin (σ₂'.part ((SSA.SC.Pool.Env.liberal M sem E F).part y.env)) σ₂'.slots g₁')
    (hhid : Disjoint l.names y.env.free)
    (hzD : supp z.1 ⊆ D)
    (hg : l.given = ∅ → g = (LzSt.shown y) ∧ g₁ = (LzSt.shown (⟨σ₂', g₁', y.env, y.wait, y.priv, y.bound,
      y.seen ∪ B ∪ l.names, y.park⟩ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))))
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    {acc : Bool} (hacc : acc = true → F y.env.env) :
    BackRestAt M sem E fz own G F bs gh D σ g z y B N l acc σ₁ g₁
      (⟨σ₂', g₁', y.env, y.wait, y.priv, y.bound, y.seen ∪ B ∪ l.names, y.park⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) :=
  proof_back_thr_out_node H hl hbs hmade hrel hstp hprod hhid hzD hg hnb hacc

end

end SSA.Ve2a996fe.SC.Pool
