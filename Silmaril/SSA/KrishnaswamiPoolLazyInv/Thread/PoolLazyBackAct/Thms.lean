module

public import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBackHeap.Thms
public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackAct.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBackAct

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackAct.lean
   Revision 4648594c6300d96144a76f874f32d20dd76526cc. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V4648594c.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace BackLib
export _root_.SSA.V35c1ddb8.SC.Pool.BackLib (supports_pool)
end BackLib

namespace FMap
export _root_.SSA.V35c1ddb8.SC.Pool.FMap (smul_eq_of_apply val_apply_of_fix)
end FMap

export _root_.SSA.V35c1ddb8.SC.Pool (bdPerm_mem smul_bind_fz supports_lzOf)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] in
/-- The ghost after a step that makes no entry. -/
theorem BkGh.made_empty (gh : BkGh 𝔸) : gh.made ∅ = gh :=
  BkGh.proof_made_empty gh

/-- **Case 1a: a step of a thread of the pool that is an action of the model.**  The target has a
finite run, of one move of the liberal environment, to a state in the relation with the state after
the step; the pool of the rest stays, and the ghost is as it was. -/
theorem back_step_base (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hfz : ∀ (π : FinPerm 𝔸) (z : Z), fz (π • z) = π • fz z)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs).Q}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    {z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸} {k : S.Kind} {a : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml}
    (hB : LzBack M sem E fz own G bs gh D σ ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D' σ' x')
    (hK : Known (Env.lazyOf M sem E G Rs) D σ q)
    (hfit : FitsAt sem σ ((Env.lazyOf M sem E G Rs).part q) z)
    (hst : Step M sem σ ((Env.lazyOf M sem E G Rs).part q) t B N σ₁)
    (hd : Disjoint B (D ∪ supp z.1))
    (hbase : σ.pool.val t = some (Tree.node ⟨.inl k, a⟩ κ, p))
    (hsafe : SafeActs M σ) (hout : σ.out = FMap.empty) :
    ∃ (D'' : Finset 𝔸) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ', x'') ∧
      LzBack M sem E fz own G bs gh (D ∪ N ∪ supp z.1) σ₁
        ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D'' σ' x'' :=
  proof_back_step_base hW hM hI hfz hB hK hfit hst hd hbase hsafe hout

end SSA.V4648594c.SC.Pool
