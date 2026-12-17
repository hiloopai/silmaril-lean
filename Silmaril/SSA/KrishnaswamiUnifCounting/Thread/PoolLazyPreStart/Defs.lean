module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackStart.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyPre.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyPreStart.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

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

/-- **What the prefix owes just before the result is taken.**  `D` is the names known, `σ` the pool of
the round, `g` the part that the lazy environment shows, `o` the state of the liberal environment
under it (its pool is the old threads), `sn` the names seen. -/
structure PreStart (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q)
    (sn : Finset 𝔸) : Prop where
  /-- the names are known -/
  known : Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn))
  /-- the names seen are known, have the names had for good, and support the state of the liberal
  environment and the part shown -/
  seen : sn ⊆ D ∧ G ⊆ sn ∧ Supports (↑sn : Set 𝔸) o ∧ Supports (↑sn : Set 𝔸) g
  /-- the product of the old threads -/
  libProd : BigJoin (o.pool.part (E.part o.env)) o.pool.slots o.prod
  /-- some support of the pool has no stand-in of the old threads that is not made -/
  conf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) σ ∧ Disjoint s o.free
  /-- and some support of the old threads and of the state of the environment under them -/
  libConf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
    Disjoint s o.free
  /-- a thread with a result is no thread of the pool -/
  outThr : Disjoint σ.out.dom σ.pool.dom
  /-- no thread of the pool is an old thread -/
  libThr : Disjoint o.pool.pool.dom σ.pool.dom
  /-- no run token of the pool at the id of an old thread -/
  libTok : Disjoint σ.tok.dom (o.pool.pool.dom ∪ o.pool.out.dom)
  /-- no thread of the pool has the name of an entry that the old threads made -/
  libPrivThr : Disjoint o.priv σ.pool.dom
  /-- every entry of the table of the old threads is at a name that they made; no old thread that
  runs has a result -/
  libOld : o.pool.lk.dom ∪ o.pool.th.dom ⊆ o.priv ∧ Disjoint o.pool.pool.dom o.pool.out.dom
  /-- the part shown has no token at a stand-in of the old threads that is not made -/
  tkFree : Disjoint (tkn g) o.free
  /-- no name had for good is one -/
  gFree : Disjoint G o.free
  /-- the whole has no token of an entry that the old threads made -/
  oldTok : ∀ z : Part 𝔸 W Fml, FitsAt sem σ g z → Disjoint (tkn z) o.priv

end

end SSA.V710257e1.SC.Pool
