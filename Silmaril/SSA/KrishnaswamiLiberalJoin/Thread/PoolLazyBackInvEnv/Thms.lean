module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackInvEnv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackInvEnv.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool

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

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- **A step of an old thread beside the rest keeps the invariants of the source.** -/
theorem backInv_env_thr (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀) (hlb : LbThr M sem E y.env B N l₀ x₁.env)
    (hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) l₀ ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park) :
    BackInvRestAt M sem E own G gh D σ g z y B N l σ₁ g₁
      x₁ :=
  proof_backInv_env_thr H hl hlb hnew hok hprod hkeep

/-- **A move of `E` beside the old threads and the rest keeps the invariants of the source.** -/
theorem backInv_env_E (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hl : LRel NoRes l l₀)
    (hE : BsEnv sem E (y.env.pool, y.env.prod, y.env.env) B N l₀ acc
      (x₁.env.pool, x₁.env.prod, x₁.env.env))
    (hfp : x₁.env.free = y.env.free ∧ x₁.env.priv = y.env.priv)
    (hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) l₀ ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park) :
    BackInvRestAt M sem E own G gh D σ g z y B N l σ₁ g₁
      x₁ :=
  proof_backInv_env_E H hl hE hfp hnew hok hprod hkeep

end

end SSA.V6807f849.SC.Pool
