module

public import Silmaril.SSA.KrishnaswamiPoolLiberal.Thread.PoolLiberal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalJoin.lean
   Revision 2e3b0cdc4620ec7283cf76181cbfd911a16b7d46. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V2e3b0cdc.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The pool `m` is the pool `ρ` and the pool of the state `o` of the liberal environment, as one pool.
Its table is that of the liberal environment at the names of the entries that its threads made, and
that of `ρ` elsewhere. -/
structure LibMg {Q : Type u} (ρ : Cfg 𝔸 S W Fml X) (o : LibSt 𝔸 S W Fml X Q)
    (m : Cfg 𝔸 S W Fml X) : Prop where
  /-- the threads -/
  pool : Mix m.pool ρ.pool o.pool.pool
  /-- the run tokens -/
  tok : Mix m.tok ρ.tok o.pool.tok
  /-- the results -/
  out : Mix m.out ρ.out o.pool.out
  /-- the rest slots -/
  rest : Join ρ.rest o.pool.rest m.rest
  /-- the locks -/
  lk : ∀ ℓ, m.lk.val ℓ = if ℓ ∈ o.priv then o.pool.lk.val ℓ else ρ.lk.val ℓ
  /-- the entries of threads -/
  th : ∀ a, m.th.val a = if a ∈ o.priv then o.pool.th.val a else ρ.th.val a

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- **The relation.**  `v` is a state of a pool beside the liberal environment of `E`, `u` a state of
a pool beside `E`, `m` the two pools of `v` as one, and `π` the renaming: `u` is `m` beside the state of
`E`, renamed.  `G` is the names that `E` has for good. -/
structure LibJoin (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (π : FinPerm 𝔸)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m : Cfg 𝔸 S W Fml X) : Prop where
  /-- the renaming fixes the names had for good -/
  fixG : ∀ a ∈ G, π a = a
  /-- the two pools as one -/
  mg : LibMg v.2.1 v.2.2 m
  /-- the pool of the target is the one pool, renamed -/
  pool : u.2.1 = π • m
  /-- the state of `E`, renamed -/
  env : u.2.2 = π • v.2.2.env
  /-- the pool fits the liberal environment -/
  fitS : Fits sem v.2.1 ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part v.2.2)
  /-- the one pool fits `E` -/
  fitM : Fits sem m (E.part v.2.2.env)
  /-- the product of the state of the liberal environment is that of the parts of its threads with the
  part of `E` -/
  libProd : BigJoin (v.2.2.pool.part (E.part v.2.2.env)) v.2.2.pool.slots v.2.2.prod
  /-- the names of the source are known -/
  knownS : Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) v.1 v.2.1 v.2.2
  /-- the names of the target are known -/
  knownT : Known E u.1 u.2.1 u.2.2
  /-- a stand-in that is not made is a name of nothing: of no thread, of no table, of the state of `E` -/
  free : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) v.2.1 ∧ Supports (↑s : Set 𝔸) v.2.2.pool ∧
    Supports (↑s : Set 𝔸) v.2.2.env ∧ Disjoint s v.2.2.free
  /-- the table of the liberal environment has only entries that its threads made, and the table of the
  pool has none of them -/
  old : v.2.2.pool.lk.dom ∪ v.2.2.pool.th.dom ⊆ v.2.2.priv ∧
    Disjoint v.2.2.priv (v.2.1.lk.dom ∪ v.2.1.th.dom)

/-- **What is to be shown**: from two states in the relation, a step of the pool beside the liberal
environment is a step of the one pool beside `E`; a move of the liberal environment is a step of the
one pool, if it is not marked, or a move of `E` with the same mark; and the states after are in the
relation, at some renaming.  A proposition: it is not proved. -/
def LibJoinOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) : Prop :=
  ∀ (π : FinPerm 𝔸) (v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m : Cfg 𝔸 S W Fml X),
    LibJoin M sem E G π v u m →
    ((sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).step v v' →
      ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
        (sys M sem E).step u u' ∧ LibJoin M sem E G π' v' u' m') ∧
    (∀ acc : Bool, (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move v acc v' →
      ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
        ((acc = false ∧ (sys M sem E).step u u') ∨ (sys M sem E).move u acc u') ∧
        LibJoin M sem E G π' v' u' m') ∧
    (v.2.1.AtBot → u.2.1.AtBot)

end

end SSA.V2e3b0cdc.SC.Pool
