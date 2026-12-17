module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBack.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBack.lean
   Revision 35c1ddb8d54016a819c931eaf954b576c48e3f1d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

export _root_.SSA.V2a3fbcd1.SC.Pool
  (LzSt LzBd LzThr LzPub OwnKind tkn bdPerm BkGh BkStep bkSys lzOf BackPool SafeActs)

namespace LzSt
export _root_.SSA.V2a3fbcd1.SC.Pool.LzSt (shown supports_iff)
end LzSt

namespace LzPub
export _root_.SSA.V2a3fbcd1.SC.Pool.LzPub (rel stop)
end LzPub

namespace BkGh
export _root_.SSA.V2a3fbcd1.SC.Pool.BkGh (made)
end BkGh

namespace Env
export _root_.SSA.V2a3fbcd1.SC.Pool.Env (lazy lazyOf lazyMulAction rest)
end Env

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- What is known of the bindings to come, at a state: the stand-in is not bound yet, and the
environment has not seen the name. -/
structure Proph {Q : Type u} (pre : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y Q) : Prop where
  /-- the stand-in is not bound -/
  wait : ∀ b ∈ pre, b.1 ∈ x.wait
  /-- the name is not seen -/
  seen : ∀ b ∈ pre, b.2 ∉ x.seen
  /-- a name is bound once -/
  nodup : (pre.map Prod.snd).Nodup
  /-- a name that is bound to later is no name of a binding made -/
  apart : ∀ b ∈ pre, ∀ c ∈ x.bound, b.2 ≠ c.1 ∧ b.2 ≠ c.2
  /-- no name of a binding made is a stand-in -/
  made : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait

/-- The bindings to come at a state, with what is known of them: `bs` is the list of all the bindings of
the run. -/
def PrAt {Q : Type u} (bs : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y Q) : Prop :=
  ∃ pre, bs = pre ++ x.bound ∧ Proph pre x

/-- **The table of the target.**  An entry of the own table of the rest, renamed, is an entry: one that
the rest made, or a private copy; a private copy of a thread that the table of the pool has not is
none.  A private copy of a lock that is held is not read: the entry is that of the table of the pool
(a copy that is held says nothing that the table of the pool does not say, and the lock may have been
released there since).  Elsewhere it is the table of the pool, without the entries of `Pc` and without
the entries whose cell, or handle, is parked. -/
structure BackTbl {Q : Type u} [MulAction (FinPerm 𝔸) Q] (ρ : FinPerm 𝔸) (Pc : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml Z) (x : LzSt 𝔸 S W Fml Y Q) (σ' : Cfg 𝔸 S W Fml Y) : Prop where
  /-- the locks -/
  lk : ∀ ℓ, σ'.lk.val ℓ =
    match (ρ • x.pool).lk.val ℓ with
    | some e => if ℓ ∈ x.priv ∨ e.2.isHeld = false then some e else σ.lk.val ℓ
    | none => if ℓ ∈ Pc ∨ ℓ ∈ x.park.2.2.1.dom then none else σ.lk.val ℓ
  /-- the threads -/
  th : ∀ a, σ'.th.val a =
    if a ∈ (ρ • x.pool).th.dom then
      (if a ∈ x.priv ∨ a ∈ σ.th.dom then (ρ • x.pool).th.val a else none)
    else if a ∈ Pc ∨ a ∈ x.park.2.1.dom then none else σ.th.val a

/-- **The state of the liberal environment of the target.**  Its pool has the old threads and the
threads of the pool of the source, read at the type of the old ones by `fz`; its table is the table of
the old threads, and the table of the pool at the names of `Pc`.  `gE` is the part of `E`, `U` the names
that are bound later, `D` the names known in the source. -/
structure BackLib {Q : Type u} (fz : Z → Y) (U Pc D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z)
    (o : LibSt 𝔸 S W Fml Y Q) (gE : Part 𝔸 W Fml) (x' : LibSt 𝔸 S W Fml Y Q) : Prop where
  /-- the threads -/
  pool : ∀ a, x'.pool.pool.val a = (o.pool.pool.val a).orElse fun _ =>
    (σ.pool.val a).map fun e => (Tree.bind e.1 fun z => Tree.ret (fz z), e.2)
  /-- the run tokens -/
  tok : ∀ a, x'.pool.tok.val a = (o.pool.tok.val a).orElse fun _ => σ.tok.val a
  /-- the outbox: the pool of the source has no result -/
  out : x'.pool.out = o.pool.out
  /-- the rest slots -/
  rest : Join o.pool.rest σ.rest x'.pool.rest
  /-- the locks -/
  lk : ∀ ℓ, x'.pool.lk.val ℓ = if ℓ ∈ Pc then σ.lk.val ℓ else o.pool.lk.val ℓ
  /-- the entries of threads -/
  th : ∀ a, x'.pool.th.val a = if a ∈ Pc then σ.th.val a else o.pool.th.val a
  /-- the product -/
  prod : BigJoin (x'.pool.part gE) x'.pool.slots x'.prod
  /-- the state of `E` -/
  env : x'.env = o.env
  /-- the stand-ins that are not made: those of the old threads, and the names that are bound later
  and are not known in the source -/
  free : o.free ⊆ x'.free ∧ x'.free ⊆ o.free ∪ (U \ D) ∧ U \ D ⊆ x'.free
  /-- the names of its entries -/
  priv : x'.priv = o.priv ∪ Pc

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
  /-- the entries that the rest made are not entries of the table of the pool -/
  privApart : Disjoint x.priv (σ.lk.dom ∪ σ.th.dom)
  /-- nor are the entries that the old threads made -/
  libPrivApart : Disjoint x.env.priv (σ.lk.dom ∪ σ.th.dom)
  /-- the entries of `Pc` are entries of the table of the pool -/
  pcIn : gh.Pc ⊆ σ.lk.dom ∪ σ.th.dom
  /-- their names are known -/
  pcD : gh.Pc ⊆ D
  /-- they are not entries of the own table of the rest, nor of the old threads -/
  pcApart : Disjoint gh.Pc (x.pool.lk.dom ∪ x.pool.th.dom ∪ x.priv ∪ x.env.pool.lk.dom ∪
    x.env.pool.th.dom ∪ x.env.priv)
  /-- the root is the identity outside `Pc` -/
  rtOut : ∀ n, n ∉ gh.Pc → gh.rt n = n
  /-- a root is outside `Pc` -/
  rtIn : ∀ n ∈ gh.Pc, gh.rt n ∉ gh.Pc
  /-- a thread of the pool: its tokens at `Pc` have its root -/
  tsThr : ∀ s c p, σ.pool.val s = some (c, p) → ∀ n ∈ tkn p, n ∈ gh.Pc → gh.rt n = gh.rt s
  /-- a lock of `Pc`: the tokens at `Pc` of what it keeps, and of the parts of its formula, have its
  root -/
  tsLkIn : ∀ ℓ ∈ gh.Pc, ∀ R e, σ.lk.val ℓ = some (R, e) →
    (∀ n ∈ tkn e.part, n ∈ gh.Pc → gh.rt n = gh.rt ℓ) ∧
      ∀ p ∈ sem R, ∀ n ∈ tkn p, n ∈ gh.Pc → gh.rt n = gh.rt ℓ
  /-- a thread of `Pc`: the tokens at `Pc` of what it left have its root -/
  tsThIn : ∀ a ∈ gh.Pc, ∀ Q e, σ.th.val a = some (Q, e) →
    ∀ n ∈ tkn e.part, n ∈ gh.Pc → gh.rt n = gh.rt a
  /-- a lock outside `Pc`: what it keeps has no token of `Pc` and none of an entry that the old threads
  made, and no part of its formula has a token of `Pc` -/
  tsLkOut : ∀ ℓ, ℓ ∉ gh.Pc → ∀ R e, σ.lk.val ℓ = some (R, e) →
    Disjoint (tkn e.part) (gh.Pc ∪ x.env.priv) ∧ ∀ p ∈ sem R, Disjoint (tkn p) gh.Pc
  /-- a thread outside `Pc`: what it left has no token of `Pc` and none of an entry that the old threads
  made, and its formula names no entry of its family -/
  tsThOut : ∀ a, a ∉ gh.Pc → ∀ Q e, σ.th.val a = some (Q, e) →
    Disjoint (tkn e.part) (gh.Pc ∪ x.env.priv) ∧ ∀ n ∈ gh.Pc, gh.rt n = a → n ∉ supp Q
  /-- a thread of the pool has no token of an entry that the old threads made -/
  tsOld : ∀ s c p, σ.pool.val s = some (c, p) → Disjoint (tkn p) x.env.priv
  /-- the lazy side has no token of `Pc`, and none of an entry that the old threads made: the rest, its
  own table, the old threads, `E` -/
  tsEnv : Disjoint (tkn x.prod) (gh.Pc ∪ x.env.priv)

variable {M : Machine 𝔸 S W}

/-- **The relation of the way back.**  The source: the names known `D`, the pool `σ`, the part `g` that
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

instance Env.lazyOfMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) :
    MulAction (FinPerm 𝔸) (Env.lazyOf M sem E G Rs).Q :=
  Env.lazyMulAction M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) G
    (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs fun _ => False

/-- **What is to be shown of a step of the pool** beside the lazy environment: from a state of the target
in the relation, the target has a finite run to a state in the relation with the state after the
step.  The names of the source are known; the pool has no result after the step, its actions are
safe, and the bindings to come are known at the state after. -/
def BackStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (bs : List (𝔸 × 𝔸)) : Prop :=
  ∀ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs).Q) (gh : BkGh 𝔸)
    (v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸)
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBack M sem E fz own G bs gh D σ ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D' σ' x' →
    Known (Env.lazyOf M sem E G Rs) D σ q →
    BkStep M sem (Env.lazyOf M sem E G Rs) ((D, σ, q), gh) v →
    SafeActs M σ → v.1.2.1.out = FMap.empty → PrAt bs (lzOf v.1.2.2) →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'') ∧
      LzBack M sem E fz own G bs v.2 v.1.1 v.1.2.1 ((Env.lazyOf M sem E G Rs).part v.1.2.2)
        (lzOf v.1.2.2) D'' σ'' x''

/-- **What is to be shown of a move of the lazy environment**: the same, and if the move is marked the
run of the target has a marked move. -/
def BackMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (bs : List (𝔸 × 𝔸)) : Prop :=
  ∀ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs).Q) (gh : BkGh 𝔸)
    (acc : Bool) (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q)
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBack M sem E fz own G bs gh D σ ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D' σ' x' →
    Known (Env.lazyOf M sem E G Rs) D σ q →
    (sys M sem (Env.lazyOf M sem E G Rs)).move (D, σ, q) acc v →
    σ.out = FMap.empty → v.2.1.out = FMap.empty → PrAt bs (lzOf v.2.2) →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBack M sem E fz own G bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs).part v.2.2)
        (lzOf v.2.2) D'' σ'' x'' ∧
      (acc = false →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'')) ∧
      (acc = true → ∃ s₁ s₂,
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') s₁ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move s₁ true s₂ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach s₂ (D'', σ'', x''))

end Stage

end SSA.V35c1ddb8.SC.Pool
