module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBack.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBack.lean
   Revision 4648594c6300d96144a76f874f32d20dd76526cc. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V4648594c.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

export _root_.SSA.V2a3fbcd1.SC.Pool
  (LzSt LzBd LzThr LzPub OwnKind tkn bdPerm lzOf BackPool SafeActs)
export _root_.SSA.V35c1ddb8.SC.Pool (Proph PrAt BackTbl BackLib)

namespace LzSt
export _root_.SSA.V2a3fbcd1.SC.Pool.LzSt (shown supports_iff)
end LzSt

namespace LzPub
export _root_.SSA.V2a3fbcd1.SC.Pool.LzPub (rel stop)
end LzPub

namespace Env
export _root_.SSA.V2a3fbcd1.SC.Pool.Env (lazy lazyOf lazyMulAction rest)
export _root_.SSA.V35c1ddb8.SC.Pool.Env (lazyOfMulAction)
end Env

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The ghost of a state: the names of the entries that the threads of the pool have made, since the
first state.  An entry stays in it when it leaves the table. -/
structure BkGh (𝔸 : Type u) : Type u where
  /-- the names of the entries that the threads of the pool have made -/
  Pc : Finset 𝔸

/-- The ghost after a thread has made the entries of `A`. -/
def BkGh.made (gh : BkGh 𝔸) (A : Finset 𝔸) : BkGh 𝔸 :=
  ⟨gh.Pc ∪ A⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-! ## The system with the ghost -/

/-- A step of the pool beside `L`, with the ghost: the entries that the step makes are entries of
`Pc`. -/
inductive BkStep (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (L : SSA.Pool.Env 𝔸 W Fml Z) :
    (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸 → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸 → Prop
  | mk {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {q : L.Q} {t : 𝔸} {B N : Finset 𝔸}
      {z : Part 𝔸 W Fml} {gh : BkGh 𝔸} :
      FitsAt sem σ (L.part q) z → Step M sem σ (L.part q) t B N σ' → Disjoint B (D ∪ supp z.1) →
      BkStep M sem L ((D, σ, q), gh)
        ((D ∪ N ∪ supp z.1, σ', q),
          gh.made ((σ'.lk.dom ∪ σ'.th.dom) \ (σ.lk.dom ∪ σ.th.dom)))

/-- The system of a pool beside `L`, with the ghost.  A move keeps the ghost. -/
def bkSys (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (L : SSA.Pool.Env 𝔸 W Fml Z) :
    Sys ((Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸) where
  step := BkStep M sem L
  move v acc v' := (sys M sem L).move v.1 acc v'.1 ∧ v'.2 = v.2
  bot v := v.1.2.1.AtBot

/-- **The invariants of the relation.**  `G` is the names that the lazy environment has for good, `own`
the names that a state of the model owns, `gL` the part of the liberal environment, `gE` the part of
`E`. -/
structure BackInv {Q : Type u} [MulAction (FinPerm 𝔸) Q] (sem : Fml → Set (Part 𝔸 W Fml))
    (own : W → Finset 𝔸) (G : Finset 𝔸) (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)) (gL gE : Part 𝔸 W Fml) : Prop where
  /-- the product is that of the parts of the pool of the rest with the part `gL` of the liberal
  environment -/
  prodOk : BigJoin (x.pool.part gL) x.pool.slots x.prod
  /-- the product of the state of the liberal environment is that of the parts of the old threads with
  the part `gE` of `E` -/
  libProd : BigJoin (x.env.pool.part gE) x.env.pool.slots x.env.prod
  /-- a set of names seen that has no stand-in, and has the names had for good, supports the state of
  the liberal environment: the permutation of the bindings to come fixes it -/
  libFix : ∃ s : Finset 𝔸, G ⊆ s ∧ Supports (↑s : Set 𝔸) x.env ∧ s ⊆ x.seen ∧ Disjoint s x.wait
  /-- no thread of the pool has the id of an old thread -/
  libThr : Disjoint x.env.pool.pool.dom σ.pool.dom
  /-- no name of an entry of the own table of the rest is a stand-in -/
  ownWait : Disjoint (x.pool.lk.dom ∪ x.pool.th.dom) x.wait
  /-- the lazy side has no token at a stand-in -/
  tkWait : Disjoint (tkn x.prod) x.wait
  /-- an entry that the rest made is no stand-in -/
  privWait : Disjoint x.priv x.wait
  /-- the names seen: those had for good are seen -/
  seenG : G ⊆ x.seen
  /-- the names seen are known -/
  seenD : x.seen ⊆ D
  /-- the names seen support the pool of the rest -/
  seenPool : Supports (↑x.seen : Set 𝔸) x.pool
  /-- and the product -/
  seenProd : Supports (↑x.seen : Set 𝔸) x.prod
  /-- and the state of the liberal environment -/
  seenEnv : Supports (↑x.seen : Set 𝔸) x.env
  /-- the stand-ins are seen -/
  seenWait : x.wait ⊆ x.seen
  /-- the names of the entries of the rest are seen -/
  seenPriv : x.priv ⊆ x.seen
  /-- the pool has no stand-in that is not bound, and none that is not made -/
  conf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) σ ∧ Disjoint s (x.wait ∪ x.env.free)
  /-- the old threads and `E` have none -/
  libConf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x.env.pool ∧ Supports (↑s : Set 𝔸) x.env.env ∧
    Disjoint s (x.wait ∪ x.env.free)
  /-- the lazy side owns no stand-in -/
  noOwn : Disjoint (own x.prod.1) x.wait
  /-- a token parked has no state of the model -/
  parkHeap : x.park.1 = emp
  /-- a private copy of a lock that is free: the table of the pool has the lock held, with the formula
  of the copy -/
  cpLk : ∀ ℓ R r, x.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ x.priv → σ.lk.val ℓ = some (R, .held)
  /-- a private copy of a lock that is free: the lazy side has a share of its cell, not held -/
  cpFree : ∀ ℓ R r, x.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ x.priv →
    ∃ cl : LCell Fml, x.prod.2.2.1.val ℓ = some cl ∧ cl.held = false
  /-- a cell parked: the table of the pool has the lock held, and the own table has it not -/
  deadLk : ∀ ℓ ∈ x.park.2.2.1.dom, ℓ ∉ x.pool.lk.dom ∧ ∃ R, σ.lk.val ℓ = some (R, .held)
  /-- a private copy of a thread: it has stopped; it is no thread of the pool or of the rest; the table of
  the pool has it running with the formula of the copy, or has it not -/
  cpTh : ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σ.pool.dom ∧ a ∉ x.pool.pool.dom ∧
    ∃ Q p, x.pool.th.val a = some (Q, .stopped p) ∧
      (σ.th.val a = none ∨ σ.th.val a = some (Q, .running))
  /-- a handle parked: the table of the pool has the thread running, and the own table has it not -/
  deadTh : ∀ a ∈ x.park.2.1.dom, a ∉ x.pool.th.dom ∧ ∃ Q, σ.th.val a = some (Q, .running)
  /-- a handle parked is of no thread of the pool or of the rest -/
  deadThr : ∀ a ∈ x.park.2.1.dom, a ∉ σ.pool.dom ∧ a ∉ x.pool.pool.dom
  /-- the entries that the rest made are not entries of the table of the pool -/
  privApart : Disjoint x.priv (σ.lk.dom ∪ σ.th.dom)
  /-- nor are the entries that the old threads made -/
  libPrivApart : Disjoint x.env.priv (σ.lk.dom ∪ σ.th.dom)
  /-- the names of `Pc` are no stand-ins, and no stand-ins that are not made -/
  pcFree : Disjoint gh.Pc (x.wait ∪ x.env.free)
  /-- the names of `Pc` are known -/
  pcD : gh.Pc ⊆ D
  /-- they are not entries of the own table of the rest, nor of the old threads -/
  pcApart : Disjoint gh.Pc (x.pool.lk.dom ∪ x.pool.th.dom ∪ x.priv ∪ x.env.pool.lk.dom ∪
    x.env.pool.th.dom ∪ x.env.priv)
  /-- a thread of the pool whose id is not of `Pc`: the formula of its run token has no name of `Pc`
  (the thread is there from the first state, and a name of `Pc` is made after it) -/
  tokOut : ∀ a, a ∉ gh.Pc → ∀ Q, σ.tok.val a = some Q → Disjoint (supp Q) gh.Pc
  /-- a lock outside `Pc`: what it keeps has no token of `Pc` and none of an entry that the old threads
  made, and no part of its formula has a token of `Pc` -/
  tsLkOut : ∀ ℓ, ℓ ∉ gh.Pc → ∀ R e, σ.lk.val ℓ = some (R, e) →
    Disjoint (tkn e.part) (gh.Pc ∪ x.env.priv) ∧ ∀ p ∈ sem R, Disjoint (tkn p) gh.Pc
  /-- a thread outside `Pc`: what it left has no token of `Pc` and none of an entry that the old threads
  made -/
  tsThOut : ∀ a, a ∉ gh.Pc → ∀ Q e, σ.th.val a = some (Q, e) →
    Disjoint (tkn e.part) (gh.Pc ∪ x.env.priv)
  /-- a thread of the pool has no token of an entry that the old threads made -/
  tsOld : ∀ s c p, σ.pool.val s = some (c, p) → Disjoint (tkn p) x.env.priv
  /-- the lazy side has no token of `Pc`, and none of an entry that the old threads made: the rest, its
  own table, the old threads, `E` -/
  tsEnv : Disjoint (tkn x.prod) (gh.Pc ∪ x.env.priv)

variable {M : Machine 𝔸 S W}

/-- **The relation of the way back, what it says of the target.**  The source: the names known `D`, the
pool `σ`, the part `g` that the lazy environment shows, the state `x` of its rest layer, the ghost `gh`.
The target: the names known `D'`, the pool `σ'` of the rest, and the state `x'` of the liberal
environment of `E`.  `bs` is the list of all the bindings of the run, `fz` reads a result of the pool of
the source at the type of the results of the rest.  The invariants of the source, `BackInv`, are not
part of it. -/
def LzBackT (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (bs : List (𝔸 × 𝔸)) (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g : Part 𝔸 W Fml)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q) : Prop :=
  ∃ pre : List (𝔸 × 𝔸), bs = pre ++ x.bound ∧ Proph pre x ∧
    BackPool (bdPerm pre) σ x σ' ∧ BackTbl (bdPerm pre) gh.Pc σ x σ' ∧
    BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x' ∧
    (∀ h z : W, Join h g.1 z → ∃ z', Join h (bdPerm pre • x.prod.1) z') ∧
    D' ⊆ D ∪ (bs.map Prod.snd).toFinset ∧
    Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x')

/-- **The relation of the way back, with the invariants of the source.**  The source: the names known `D`, the pool `σ`, the part `g` that
the lazy environment shows, the state `x` of its rest layer, the ghost `gh`.  The target: the names
known `D'`, the pool `σ'` of the rest, and the state `x'` of the liberal environment of `E`.  `bs` is the list
of all the bindings of the run, `fz` reads a result of the pool of the source at the type of the
results of the rest. -/
def LzBack (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (bs : List (𝔸 × 𝔸)) (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g : Part 𝔸 W Fml)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q) : Prop :=
  ∃ pre : List (𝔸 × 𝔸), bs = pre ++ x.bound ∧ Proph pre x ∧
    BackPool (bdPerm pre) σ x σ' ∧ BackTbl (bdPerm pre) gh.Pc σ x σ' ∧
    BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x' ∧
    BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env) (E.part x.env.env) ∧
    (∀ h z : W, Join h g.1 z → ∃ z', Join h (bdPerm pre • x.prod.1) z') ∧
    D' ⊆ D ∪ (bs.map Prod.snd).toFinset ∧
    Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x')

section Stage

/-- The invariants of the source at a state of the system with the ghost. -/
def BackInvAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸) : Prop :=
  BackInv (Q := E.Q) sem own G v.2 v.1.1 v.1.2.1 (lzOf v.1.2.2)
    ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part (lzOf v.1.2.2).env) (E.part (lzOf v.1.2.2).env.env)

/-- **What is to be shown of the source alone**: a transition of the system with the ghost, from a
state at which the names are known and the invariants hold, with no result before and after, keeps the
invariants.  A proposition, not a theorem: it is not proved. -/
def BackInvOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) : Prop :=
  ∀ v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸,
    (bkSys M sem (Env.lazyOf M sem E G Rs)).tr v v' →
    Known (Env.lazyOf M sem E G Rs) v.1.1 v.1.2.1 v.1.2.2 →
    v.1.2.1.out = FMap.empty → v'.1.2.1.out = FMap.empty →
    BackInvAt M sem E own G Rs v → BackInvAt M sem E own G Rs v'

/-- **What is to be shown of a step of the pool** beside the lazy environment: from a state of the target
in the relation, the target has a finite run to a state in the relation with the state after the
step.  The names of the source are known and its invariants hold, before the step and after it; the
pool has no result after the step, its actions are safe, and the bindings to come are known at the
state after. -/
def BackStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (bs : List (𝔸 × 𝔸)) : Prop :=
  ∀ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs).Q) (gh : BkGh 𝔸)
    (v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸)
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E fz bs gh D σ ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D' σ' x' →
    BackInvAt M sem E own G Rs ((D, σ, q), gh) →
    Known (Env.lazyOf M sem E G Rs) D σ q →
    BkStep M sem (Env.lazyOf M sem E G Rs) ((D, σ, q), gh) v →
    SafeActs M σ → v.1.2.1.out = FMap.empty → PrAt bs (lzOf v.1.2.2) →
    BackInvAt M sem E own G Rs v →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'') ∧
      LzBackT M sem E fz bs v.2 v.1.1 v.1.2.1 ((Env.lazyOf M sem E G Rs).part v.1.2.2)
        (lzOf v.1.2.2) D'' σ'' x''

/-- **What is to be shown of a move of the lazy environment**: the same, and if the move is marked the
run of the target has a marked move. -/
def BackMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (bs : List (𝔸 × 𝔸)) : Prop :=
  ∀ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs).Q) (gh : BkGh 𝔸)
    (acc : Bool) (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q)
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E fz bs gh D σ ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D' σ' x' →
    BackInvAt M sem E own G Rs ((D, σ, q), gh) →
    Known (Env.lazyOf M sem E G Rs) D σ q →
    (sys M sem (Env.lazyOf M sem E G Rs)).move (D, σ, q) acc v →
    σ.out = FMap.empty → v.2.1.out = FMap.empty → PrAt bs (lzOf v.2.2) →
    BackInvAt M sem E own G Rs (v, gh) →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E fz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs).part v.2.2)
        (lzOf v.2.2) D'' σ'' x'' ∧
      (acc = false →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'')) ∧
      (acc = true → ∃ s₁ s₂,
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') s₁ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move s₁ true s₂ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach s₂ (D'', σ'', x''))

end Stage

end SSA.V4648594c.SC.Pool
