module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazy.Thms
public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBack.lean
   Revision 2a3fbcd13e38ad185ed8acbcb285670799c42afa. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V2a3fbcd1.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The names of the tokens of a part: of its handles, its cells and its run tokens. -/
def tkn (p : Part 𝔸 W Fml) : Finset 𝔸 := p.2.1.dom ∪ p.2.2.1.dom ∪ p.2.2.2.dom

/-- The permutation of a list of bindings: the product of the swaps, the last of the list first. -/
def bdPerm (L : List (𝔸 × 𝔸)) : FinPerm 𝔸 := (L.map fun b => FinPerm.swap b.1 b.2).prod

/-- The ghost of a state: the names of the entries that the threads of the pool have made, and for
each of them the thread, with an id that is not such a name, in whose family it was made. -/
structure BkGh (𝔸 : Type u) : Type u where
  /-- the names of the entries that the threads of the pool have made -/
  Pc : Finset 𝔸
  /-- the root of a name: the identity outside `Pc` -/
  rt : 𝔸 → 𝔸

/-- The ghost after the thread `t` has made the entries of `A`. -/
def BkGh.made (gh : BkGh 𝔸) (t : 𝔸) (A : Finset 𝔸) : BkGh 𝔸 :=
  ⟨gh.Pc ∪ A, fun n => if n ∈ A then gh.rt t else gh.rt n⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-! ## The system with the ghost -/

/-- A step of the pool beside `L`, with the ghost: the entries that the step makes are entries of `Pc`,
with the root of the thread that steps. -/
inductive BkStep (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (L : SSA.Pool.Env 𝔸 W Fml Z) :
    (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸 → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸 → Prop
  | mk {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {q : L.Q} {t : 𝔸} {B N : Finset 𝔸}
      {z : Part 𝔸 W Fml} {gh : BkGh 𝔸} :
      FitsAt sem σ (L.part q) z → Step M sem σ (L.part q) t B N σ' → Disjoint B (D ∪ supp z.1) →
      BkStep M sem L ((D, σ, q), gh)
        ((D ∪ N ∪ supp z.1, σ', q),
          gh.made t ((σ'.lk.dom ∪ σ'.th.dom) \ (σ.lk.dom ∪ σ.th.dom)))

/-- The system of a pool beside `L`, with the ghost.  A move keeps the ghost. -/
def bkSys (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (L : SSA.Pool.Env 𝔸 W Fml Z) :
    Sys ((Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸) where
  step := BkStep M sem L
  move v acc v' := (sys M sem L).move v.1 acc v'.1 ∧ v'.2 = v.2
  bot v := v.1.2.1.AtBot

/-! ## The relation -/

/-- The state of the rest layer at a state of an environment with bindings: a middle state is read as
the state after its move. -/
def lzOf {Q : Type u} : Q ⊕ (Q × Part 𝔸 W Fml) → Q
  | .inl x => x
  | .inr x => x.1

/-- What is known of the bindings to come, at a state: the stand-in is not bound yet, and the
environment has not seen the name. -/
structure Proph {Q : Type u} (pre : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y Q) : Prop where
  /-- the stand-in is not bound -/
  wait : ∀ b ∈ pre, b.1 ∈ x.wait
  /-- the name is not seen -/
  seen : ∀ b ∈ pre, b.2 ∉ x.seen
  /-- a name is bound once -/
  nodup : (pre.map Prod.snd).Nodup

/-- The bindings to come at a state, with what is known of them: `bs` is the list of all the bindings of
the run. -/
def PrAt {Q : Type u} (bs : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y Q) : Prop :=
  ∃ pre, bs = pre ++ x.bound ∧ Proph pre x

/-- **The pool of the target**: the threads, the run tokens and the outbox of the rest, renamed.  Its
rest slot is that of the rest without the tokens parked, with the parts of the phantoms: the private
copies of threads that the table of the pool has not. -/
structure BackPool {Q : Type u} [MulAction (FinPerm 𝔸) Q] (ρ : FinPerm 𝔸)
    (σ : Cfg 𝔸 S W Fml Z) (x : LzSt 𝔸 S W Fml Y Q) (σ' : Cfg 𝔸 S W Fml Y) : Prop where
  /-- the threads -/
  pool : σ'.pool = (ρ • x.pool).pool
  /-- the run tokens -/
  tok : σ'.tok = (ρ • x.pool).tok
  /-- the outbox -/
  out : σ'.out = (ρ • x.pool).out
  /-- the rest slot -/
  rest : ∃ r₀ ph : Part 𝔸 W Fml, Join r₀ x.park x.pool.rest ∧
    BigJoin (fun a => ((x.pool.th.val a).map fun e => e.2.part).getD emp)
      (x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ σ.th.dom) ph ∧
    Join (ρ • r₀) (ρ • ph) σ'.rest

/-- **The table of the target.**  An entry of the own table of the rest, renamed, is an entry: one that
the rest made, or a private copy; a private copy of a thread that the table of the pool has not is
none.  Elsewhere it is the table of the pool, without the entries of `Pc` and without the entries
whose cell, or handle, is parked. -/
structure BackTbl {Q : Type u} [MulAction (FinPerm 𝔸) Q] (ρ : FinPerm 𝔸) (Pc : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml Z) (x : LzSt 𝔸 S W Fml Y Q) (σ' : Cfg 𝔸 S W Fml Y) : Prop where
  /-- the locks -/
  lk : ∀ ℓ, σ'.lk.val ℓ =
    if ℓ ∈ (ρ • x.pool).lk.dom then (ρ • x.pool).lk.val ℓ
    else if ℓ ∈ Pc ∨ ℓ ∈ x.park.2.2.1.dom then none else σ.lk.val ℓ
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
  /-- the stand-ins that are not made: those of the old threads, and names that are bound later; a
  name that is bound later and is not known in the source is one -/
  free : o.free ⊆ x'.free ∧ x'.free ⊆ o.free ∪ U ∧ U \ D ⊆ x'.free
  /-- the names of its entries -/
  priv : x'.priv = o.priv ∪ Pc

/-- **The invariants of the relation.**  `G` is the names that the lazy environment has for good, `own`
the names that a state of the model owns, `gL` the part of the liberal environment. -/
structure BackInv {Q : Type u} [MulAction (FinPerm 𝔸) Q] (sem : Fml → Set (Part 𝔸 W Fml))
    (own : W → Finset 𝔸) (G : Finset 𝔸) (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)) (gL : Part 𝔸 W Fml) : Prop where
  /-- the product is that of the parts of the pool of the rest with the part `gL` of the liberal
  environment -/
  prodOk : BigJoin (x.pool.part gL) x.pool.slots x.prod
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
  /-- a private copy of a lock: the table of the pool has the lock held, with the formula of the
  copy -/
  cpLk : ∀ ℓ ∈ x.pool.lk.dom, ℓ ∉ x.priv →
    ∃ R e, x.pool.lk.val ℓ = some (R, e) ∧ σ.lk.val ℓ = some (R, .held)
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
  /-- a lock outside `Pc`: what it keeps has no token of `Pc`, and no part of its formula has one -/
  tsLkOut : ∀ ℓ, ℓ ∉ gh.Pc → ∀ R e, σ.lk.val ℓ = some (R, e) →
    Disjoint (tkn e.part) gh.Pc ∧ ∀ p ∈ sem R, Disjoint (tkn p) gh.Pc
  /-- a thread outside `Pc`: what it left has no token of `Pc`, and its formula names no entry of its
  family -/
  tsThOut : ∀ a, a ∉ gh.Pc → ∀ Q e, σ.th.val a = some (Q, e) →
    Disjoint (tkn e.part) gh.Pc ∧ ∀ n ∈ gh.Pc, gh.rt n = a → n ∉ supp Q
  /-- the lazy side has no token of `Pc`: the rest, its own table, the old threads, `E` -/
  tsEnv : Disjoint (tkn x.prod) gh.Pc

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
    BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env) ∧
    (∀ h z : W, Join h g.1 z → ∃ z', Join h (bdPerm pre • x.prod.1) z') ∧
    D' ⊆ D ∪ (bs.map Prod.snd).toFinset ∧
    Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x')

/-- A thread of the pool that is at an action of the model does not fault from its part alone. -/
def SafeActs (M : Machine 𝔸 S W) (σ : Cfg 𝔸 S W Fml Z) : Prop :=
  ∀ (t : 𝔸) (k : S.Kind) (v : S.Arg k)
    (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Z) (p : Part 𝔸 W Fml),
    σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) → M.step ⟨k, v⟩ p.1 ≠ none

section Stage


/-- The lazy environment of the stage: over the liberal environment of `E`, with the stand-ins that
are not made hidden, and no step of a thread marked. -/
abbrev Env.lazyOf (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) : SSA.Pool.Env 𝔸 W Fml Z :=
  Env.lazy M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) G
    (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs fun _ => False

/-- **What is to be shown of a step of the pool** beside the lazy environment: from a state of the target
in the relation, the target has a finite run to a state in the relation with the state after the
step.  The pool has no result after the step, its actions are safe, and the bindings to come are
known at the state after. -/
def BackStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (bs : List (𝔸 × 𝔸)) : Prop :=
  ∀ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs).Q) (gh : BkGh 𝔸)
    (v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸)
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBack M sem E fz own G bs gh D σ ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D' σ' x' →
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

end SSA.V2a3fbcd1.SC.Pool
