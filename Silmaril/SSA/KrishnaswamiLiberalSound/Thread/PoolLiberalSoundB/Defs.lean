module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalSoundB.lean
   Revision e4af7af9c2c80e8a1127c424e6398732ed3f78bd. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Ve4af7af9.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V6807f849.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- **The relation, in the form that holds.**  `LibJoinX` with the clause on the formula of a run
token with no entry, and the clause that the run tokens of the two pools are apart. -/
structure LibJoinF (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (π : FinPerm 𝔸)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m : Cfg 𝔸 S W Fml X) : Prop where
  base : LibJoinX M sem E G π v u m
  /-- a run token of the whole of the one pool, at a thread that has no entry in the table of the
  pool and is not at a name of an entry that the old threads made: no part of its formula has a token
  of an entry that the old threads made.  Asked at a move of `E` with the label `stop a p` for a thread
  `a` with no entry: beside the pool the part shown hides such a token of `p`, and the one pool has no
  move that drops it. -/
  loose : ∀ z : Part 𝔸 W Fml, FitsAt sem m (E.part v.2.2.env) z → ∀ (a : 𝔸) (Q : Fml),
    z.2.2.2.val a = some ⟨Q⟩ → a ∉ v.2.2.priv → v.2.1.th.val a = none →
    ∀ p ∈ sem Q, stripTok v.2.2.priv p = p
  /-- the run tokens of the pool are at no id of an old thread, and those of the old threads at no
  id of the pool.  Asked where a result is taken, with the run token of its thread if it has one:
  the token that the one pool has there is that of the pool of the result. -/
  tokApart : Disjoint v.2.1.tok.dom (v.2.2.pool.pool.dom ∪ v.2.2.pool.out.dom) ∧
    Disjoint v.2.2.pool.tok.dom (v.2.1.pool.dom ∪ v.2.1.out.dom)

/-- The clauses of the state after, but for the renaming and the names known of the target. -/
structure LibAfter (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q) (m : Cfg 𝔸 S W Fml X) : Prop where
  mg : LibMg v.2.1 v.2.2 m
  fitS : Fits sem v.2.1 ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part v.2.2)
  libProd : BigJoin (v.2.2.pool.part (E.part v.2.2.env)) v.2.2.pool.slots v.2.2.prod
  knownS : Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) v.1 v.2.1 v.2.2
  old : v.2.2.pool.lk.dom ∪ v.2.2.pool.th.dom ⊆ v.2.2.priv ∧
    Disjoint v.2.2.priv (v.2.1.lk.dom ∪ v.2.1.th.dom)
  freeX : ∃ s : Finset 𝔸, s ⊆ v.1 ∧ G ⊆ s ∧ Supports (↑s : Set 𝔸) v.2.1 ∧
    Supports (↑s : Set 𝔸) v.2.2.pool ∧ Supports (↑s : Set 𝔸) v.2.2.env ∧ Disjoint s v.2.2.free
  privIds : Disjoint v.2.2.priv (v.2.1.pool.dom ∪ v.2.1.out.dom)
  loose : ∀ z : Part 𝔸 W Fml, FitsAt sem m (E.part v.2.2.env) z → ∀ (a : 𝔸) (Q : Fml),
    z.2.2.2.val a = some ⟨Q⟩ → a ∉ v.2.2.priv → v.2.1.th.val a = none →
    ∀ p ∈ sem Q, stripTok v.2.2.priv p = p
  tokApart : Disjoint v.2.1.tok.dom (v.2.2.pool.pool.dom ∪ v.2.2.pool.out.dom) ∧
    Disjoint v.2.2.pool.tok.dom (v.2.1.pool.dom ∪ v.2.1.out.dom)

end

end SSA.Ve4af7af9.SC.Pool
