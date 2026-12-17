module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazy.Thms
public import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBack.Defs
public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms
public import Silmaril.SSA.KrishnaswamiPoolSides.Thread.PoolSides.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBack.lean
   Revision 292a06459da26711d8b4d83684745d756f962404. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V292a0645.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

export _root_.SSA.V2a3fbcd1.SC.Pool (BackPool SafeActs bdPerm lzOf tkn)

export _root_.SSA.V35c1ddb8.SC.Pool (BackLib BackTbl PrAt Proph)

export _root_.SSA.V4648594c.SC.Pool (BkGh BkStep bkSys)

namespace BackLib
export _root_.SSA.V35c1ddb8.SC.Pool.BackLib (mk)
end BackLib

namespace BackPool
export _root_.SSA.V2a3fbcd1.SC.Pool.BackPool (mk)
end BackPool

namespace BackTbl
export _root_.SSA.V35c1ddb8.SC.Pool.BackTbl (mk)
end BackTbl

namespace BkGh
export _root_.SSA.V4648594c.SC.Pool.BkGh (made mk)
end BkGh

namespace BkStep
export _root_.SSA.V4648594c.SC.Pool.BkStep (mk)
end BkStep

namespace Proph
export _root_.SSA.V35c1ddb8.SC.Pool.Proph (mk)
end Proph

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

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
  /-- no thread of the pool has the name of an entry that the rest made -/
  privThr : Disjoint x.priv σ.pool.dom
  /-- the tokens parked are in the rest slot of the pool of the rest -/
  parkRest : ∃ r₀ : Part 𝔸 W Fml, Join r₀ x.park x.pool.rest
  /-- a cell parked is whole and held -/
  parkLk : ∀ ℓ ∈ x.park.2.2.1.dom, ∃ R, x.park.2.2.1.val ℓ = some (LCell.full true R)
  /-- no token parked is of an entry that the rest made -/
  parkPriv : Disjoint (tkn x.park) x.priv
  /-- no name of a binding made is a stand-in -/
  bdWait : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait
  /-- what a lock of the table of the pool keeps has no token of an entry that the old threads made
  (for a lock outside `Pc` it is in `tsLkOut`; a lock of `Pc` is released by a thread of the pool) -/
  tsLkOld : ∀ ℓ R e, σ.lk.val ℓ = some (R, e) → Disjoint (tkn e.part) x.env.priv
  /-- nor has what a thread of the table of the pool left -/
  tsThOld : ∀ a Q e, σ.th.val a = some (Q, e) → Disjoint (tkn e.part) x.env.priv
  /-- no token that the state shows names a stand-in, in its name or in its formula (a token of an
  entry that the rest made may) -/
  shWait : Disjoint (supp (𝔸 := 𝔸) x.shown.2) x.wait
  /-- the run token of a private copy of a thread is parked -/
  cpRun : ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∈ x.park.2.2.2.dom
  /-- and so is that of a thread whose handle is parked -/
  deadRun : ∀ a ∈ x.park.2.1.dom, a ∈ x.park.2.2.2.dom
  /-- the lazy side has no token at a stand-in that is not made -/
  tkFree : Disjoint (tkn x.prod) x.env.free
  /-- no name had for good is a stand-in that is not made -/
  gFree : Disjoint G x.env.free
  /-- the id of a thread of the rest is no id of a thread of the pool, and no stand-in -/
  restThr : Disjoint x.pool.pool.dom (σ.pool.dom ∪ x.wait)
  /-- no run token of the pool is at the id of an old thread, running or with its result out -/
  libTok : Disjoint σ.tok.dom (x.env.pool.pool.dom ∪ x.env.pool.out.dom)
  /-- no thread of the pool has the name of an entry that the old threads made -/
  libPrivThr : Disjoint x.env.priv σ.pool.dom
  /-- the table of the old threads has only entries that they made, and no old thread that runs has a
  result in the outbox -/
  libOld : x.env.pool.lk.dom ∪ x.env.pool.th.dom ⊆ x.env.priv ∧
    Disjoint x.env.pool.pool.dom x.env.pool.out.dom

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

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

/-- The lazy environment of the stage: over the liberal environment of `E`, with the stand-ins that
are not made hidden, and no step of a thread marked. -/
abbrev Env.lazyOf (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) : SSA.Pool.Env 𝔸 W Fml Z :=
  Env.lazy M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) G
    (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs fun _ => False

instance Env.lazyOfMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) :
    MulAction (FinPerm 𝔸) (Env.lazyOf M sem E G Rs).Q :=
  Env.lazyMulAction M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) G
    (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs fun _ => False

/-- **The tokens of the part shown are those that the state shows.**  At a state of the rest layer it
says nothing.  At a middle state it says that the part that is shown has the tokens of the part of the
state after: the quiet move from the middle state asks it, so it holds at every state of a sequence in
which a move comes later. -/
def ShownAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (q : (Env.lazyOf M sem E G Rs).Q) : Prop :=
  ((Env.lazyOf M sem E G Rs).part q).2 = (lzOf q).shown.2

/-- **The hypotheses of the way back**, on the model, the formulas, the environment `E`, the map `fz`
and the names `own` that a state of the model owns.  (W1); the actions may inhale, do not consult
the frame, invent no name and are equivariant; the formulas are equivariant; `fz` is equivariant; (V);
`own` is kept by the permutations, is within the support, is that of the two parts of a join, and after
an action is within that before and the names made; (F), (F⁺); `E` has names. -/
structure BackHyp (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸) : Prop where
  /-- (W1) -/
  w1 : NomSepAlg.W1 𝔸 W
  /-- the actions may inhale -/
  pers : ∀ a, M.PersAct a
  /-- the actions do not consult the frame -/
  loc : ∀ a, M.LocalAct a
  /-- the actions invent no name -/
  noInv : M.NoInvent
  /-- the actions are equivariant -/
  equiv : M.Equivariant
  /-- the formulas are equivariant -/
  semEq : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  /-- `fz` is equivariant -/
  fzEq : ∀ (π : FinPerm 𝔸) (z : Z), fz (π • z) = π • fz z
  /-- (V) -/
  valSwap : ValSwap own
  /-- `own` is kept by the permutations -/
  ownEq : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding
  /-- the names owned are names of the state -/
  ownSupp : ∀ h : W, own h ⊆ supp h
  /-- the own of a part of a join is in the own of the join -/
  ownSub : ∀ a b c : W, Join a b c → own a ⊆ own c
  /-- the own of a join is in that of its two parts -/
  ownJoin : ∀ a b c : W, Join a b c → own c ⊆ own a ∪ own b
  /-- after an action the state owns names that it owned and names that the action made -/
  ownAct : ∀ (a : S.Act) (w : W) (B : Finset 𝔸) (b : S.Ret a.kind) (w' : W),
    M.ActStep a w B b w' → own w' ⊆ own w ∪ B
  /-- (F) -/
  tokNamed : TokNamed sem
  /-- (F⁺) -/
  tokSame : SSA.SC.Pool.TokSame sem
  /-- `E` has names -/
  named : E.Named G

/-- The invariants of the source at a state of the system with the ghost. -/
def BackInvAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸) : Prop :=
  BackInv (Q := E.Q) sem own G v.2 v.1.1 v.1.2.1 (lzOf v.1.2.2)
    ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part (lzOf v.1.2.2).env) (E.part (lzOf v.1.2.2).env.env)

/-- **What is to be shown of the source alone**: a transition of the system with the ghost, from a
state at which the names are known, the tokens of the part shown are those that the state shows and
the invariants hold, with no result before and after, keeps the invariants.  A proposition: it is
proved in `PoolLazyBackOk.lean` (`backInvOk`). -/
def BackInvOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) : Prop :=
  ∀ v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸,
    (bkSys M sem (Env.lazyOf M sem E G Rs)).tr v v' →
    Known (Env.lazyOf M sem E G Rs) v.1.1 v.1.2.1 v.1.2.2 →
    ShownAt M sem E G Rs v.1.2.2 → ShownAt M sem E G Rs v'.1.2.2 → SafeActs M v.1.2.1 →
    v.1.2.1.out = FMap.empty → v'.1.2.1.out = FMap.empty →
    BackInvAt M sem E own G Rs v → BackInvAt M sem E own G Rs v'

/-- **What is to be shown of a step of the pool** beside the lazy environment: from a state of the target
in the relation, the target has a finite run to a state in the relation with the state after the
step.  The names of the source are known and its invariants hold, before the step and after it; the
tokens of the part shown are those that the state shows; the pool has no result before the step and
after it, its actions are safe, and the bindings to come are known at the state after. -/
def BackStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (bs : List (𝔸 × 𝔸)) : Prop :=
  ∀ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs).Q) (gh : BkGh 𝔸)
    (v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸)
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E fz bs gh D σ ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D' σ' x' →
    BackInvAt M sem E own G Rs ((D, σ, q), gh) →
    Known (Env.lazyOf M sem E G Rs) D σ q →
    ShownAt M sem E G Rs q →
    BkStep M sem (Env.lazyOf M sem E G Rs) ((D, σ, q), gh) v →
    SafeActs M σ → σ.out = FMap.empty → v.1.2.1.out = FMap.empty → PrAt bs (lzOf v.1.2.2) →
    BackInvAt M sem E own G Rs v →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'') ∧
      LzBackT M sem E fz bs v.2 v.1.1 v.1.2.1 ((Env.lazyOf M sem E G Rs).part v.1.2.2)
        (lzOf v.1.2.2) D'' σ'' x''

/-- **What is to be shown of a move of the lazy environment**: the same, and if the move is marked the
run of the target has a marked move.  At the state after, the tokens of the part shown are those that
the state shows. -/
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
    BackInvAt M sem E own G Rs (v, gh) → ShownAt M sem E G Rs v.2.2 →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E fz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs).part v.2.2)
        (lzOf v.2.2) D'' σ'' x'' ∧
      (acc = false →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ'', x'')) ∧
      (acc = true → ∃ s₁ s₂,
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') s₁ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move s₁ true s₂ ∧
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach s₂ (D'', σ'', x''))

end

end SSA.V292a0645.SC.Pool
