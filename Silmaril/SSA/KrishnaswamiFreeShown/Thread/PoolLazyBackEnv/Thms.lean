module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackEnv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackEnv.lean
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

/-- **Case 5b: a step of an old thread in its own table.**  The old thread `s` does a step of `Step` in
the table of the old threads, not an action of the model; a quiet move.  The target: the same `Step`
of `s` in the pool of the liberal environment of the target, by `LbThr.own`; the pool of the rest does
`Move.quiet`. -/
theorem back_env_thr_own (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {g₂ g₂' : Part 𝔸 W Fml} {q : E.Q}
    {s : 𝔸} {B V P : Finset 𝔸}
    (hl : LRel NoRes l l₀) (hy : y.env = ⟨σ₂, g₂, q, V, P⟩)
    (hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E F).part y.env) l₀
      ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ (B \ V) ∪ l.names ∧ x₁.park = y.park)
    (hnb : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
      Disjoint (B ∩ V) s₀)
    (hg₂' : BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₂')
    (hst : Step M sem σ₂ (E.part q) s B N σ₂') (hl₀ : l₀ = .quiet)
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      σ₂.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hx : x₁.env = ⟨σ₂', g₂', q, V \ B, P ∪ B⟩)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = (LzSt.shown y) ∧ g₁ = (LzSt.shown x₁))
    (hold : y.env.pool.lk.dom ∪ y.env.pool.th.dom ⊆ y.env.priv ∧
      Disjoint y.env.pool.pool.dom y.env.pool.out.dom) {acc : Bool}
    (hacc : acc = true → F y.env.env) :
    BackRestAt M sem E fz own G F bs gh D σ g z y (B \ V) N l acc σ₁ g₁ x₁ :=
  proof_back_env_thr_own H hl hy hnew hok hprod hkeep hnb hg₂' hst hl₀ hna hx hzD hg hold hacc

/-- **Case 5a: a step of an old thread by `out`.**  The old thread `s` does a step of `BStep`, with a
label that makes no entry.  The target: the same `BStep` of `s` in the pool of the liberal environment
of the target, by `LbThr.out`, with the pool of the rest moving beside it with the same label. -/
theorem back_env_thr_out (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {g₂ g₂' : Part 𝔸 W Fml} {q : E.Q}
    {s : 𝔸} {B V P : Finset 𝔸}
    (hl : LRel NoRes l l₀) (hy : y.env = ⟨σ₂, g₂, q, V, P⟩)
    (hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E F).part y.env) l₀
      ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ (B \ V) ∪ l.names ∧ x₁.park = y.park)
    (hnb : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
      Disjoint (B ∩ V) s₀)
    (hg₂' : BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₂')
    (hbs : BStep M sem σ₂ s B N l₀ σ₂') (hmade : l₀.made = ∅)
    (hx : x₁.env = ⟨σ₂', g₂', q, V \ B, P⟩)
    (hzD : supp z.1 ⊆ D) (hg : l.given = ∅ → g = (LzSt.shown y) ∧ g₁ = (LzSt.shown x₁))
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l = .node (.stop a p) → stripTok y.priv p = p)
    (hold : y.env.pool.lk.dom ∪ y.env.pool.th.dom ⊆ y.env.priv ∧
      Disjoint y.env.pool.pool.dom y.env.pool.out.dom) {acc : Bool}
    (hacc : acc = true → F y.env.env) :
    BackRestAt M sem E fz own G F bs gh D σ g z y (B \ V) N l acc σ₁ g₁ x₁ :=
  proof_back_env_thr_out H hl hy hnew hok hprod hkeep hnb hg₂' hbs hmade hx hzD hg hstp hold hacc

/-- **Cases 5a, 5b: a step of an old thread beside the rest.** -/
theorem back_env_thr (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀) (hlb : LbThr M sem E y.env B N l₀ x₁.env)
    (hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E F).part y.env) l₀
      ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park)
    (hzD : supp z.1 ⊆ D) (hgv : l.given = ∅ → g = (LzSt.shown y) ∧ g₁ = (LzSt.shown x₁))
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l = .node (.stop a p) → stripTok y.priv p = p)
    (hold : y.env.pool.lk.dom ∪ y.env.pool.th.dom ⊆ y.env.priv ∧
      Disjoint y.env.pool.pool.dom y.env.pool.out.dom) {acc : Bool}
    (hacc : acc = true → F y.env.env) :
    BackRestAt M sem E fz own G F bs gh D σ g z y B N l acc σ₁ g₁
      x₁ :=
  proof_back_env_thr H hl hlb hnew hok hprod hkeep hzD hgv hstp hold hacc

end

end SSA.Ve2a996fe.SC.Pool
