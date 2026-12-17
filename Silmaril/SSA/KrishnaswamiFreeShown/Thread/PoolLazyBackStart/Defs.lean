module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackOk.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackStart.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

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

/-- **What the stage owes at the first state of the step back.**  `D` is the names known, `σ` the pool
(the threads that the round has left), `x` the state of the rest layer of the lazy environment, just
after the rest has gone on from the result of the round.  The state of the liberal environment under
it is `x.env`: its pool is the old threads. -/
structure BackStart (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) :
    Prop where
  /-- the own table of the rest is empty -/
  tbl : x.pool.toTbl = Tbl.nil
  /-- the rest has no result -/
  rout : x.pool.out = FMap.empty
  /-- the rest has made no entry -/
  priv : x.priv = ∅
  /-- no binding is made -/
  bound : x.bound = []
  /-- nothing is parked -/
  park : x.park = emp
  /-- the names are known -/
  known : Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl x)
  /-- the pool fits the part shown -/
  fit : Fits sem σ (LzSt.shown x)
  /-- the product is that of the parts of the pool of the rest with the part of the liberal
  environment -/
  prodOk : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod
  /-- the product of the state of the liberal environment is that of the parts of the old threads with
  the part of `E` -/
  libProd : BigJoin (x.env.pool.part (E.part x.env.env)) x.env.pool.slots x.env.prod
  /-- a set of names seen that has no stand-in, and has the names had for good, supports the state of
  the liberal environment -/
  libFix : ∃ s : Finset 𝔸, G ⊆ s ∧ Supports (↑s : Set 𝔸) x.env ∧ s ⊆ x.seen ∧ Disjoint s x.wait
  /-- the names seen support the pool of the rest -/
  seenPool : Supports (↑x.seen : Set 𝔸) x.pool
  /-- the stand-ins are seen -/
  seenWait : x.wait ⊆ x.seen
  /-- the pool has no stand-in, and none that is not made -/
  conf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) σ ∧ Disjoint s (x.wait ∪ x.env.free)
  /-- the old threads and `E` have none -/
  libConf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x.env.pool ∧ Supports (↑s : Set 𝔸) x.env.env ∧
    Disjoint s (x.wait ∪ x.env.free)
  /-- the lazy side owns no stand-in -/
  noOwn : Disjoint (own x.prod.1) x.wait
  /-- no token of the lazy side names a stand-in, in its name or in its formula -/
  shWait : Disjoint (supp (𝔸 := 𝔸) (LzSt.shown x).2) x.wait
  /-- the id of a thread of the rest is no id of a thread of the pool, and no stand-in -/
  restThr : Disjoint x.pool.pool.dom (σ.pool.dom ∪ x.wait)
  /-- no thread of the pool has the id of an old thread -/
  libThr : Disjoint x.env.pool.pool.dom σ.pool.dom
  /-- no run token of the pool is at the id of an old thread, running or with its result out -/
  libTok : Disjoint σ.tok.dom (x.env.pool.pool.dom ∪ x.env.pool.out.dom)
  /-- no thread of the pool has the name of an entry that the old threads made -/
  libPrivThr : Disjoint x.env.priv σ.pool.dom
  /-- the table of the old threads has only entries that they made, and no old thread that runs has a
  result in the outbox -/
  libOld : x.env.pool.lk.dom ∪ x.env.pool.th.dom ⊆ x.env.priv ∧
    Disjoint x.env.pool.pool.dom x.env.pool.out.dom
  /-- the lazy side has no token at a stand-in that is not made -/
  tkFree : Disjoint (tkn x.prod) x.env.free
  /-- no name had for good is a stand-in that is not made -/
  gFree : Disjoint G x.env.free
  /-- the whole of the source has no token of an entry that the old threads made: no thread of the pool,
  no run token, no entry of its table, its rest slot and the lazy side have one -/
  oldTok : ∀ z : Part 𝔸 W Fml, FitsAt sem σ (LzSt.shown x) z → Disjoint (tkn z) x.env.priv

end

end SSA.Ve2a996fe.SC.Pool
