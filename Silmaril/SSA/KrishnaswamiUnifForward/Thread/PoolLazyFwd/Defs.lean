module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyPreStart.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolResume.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwd.lean
   Revision c314fd3e43d75001809225c02af0b151f555c373. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Vc314fd3e.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- **The pool of the round at the two types.**  The pool `σ` has the threads of `σr` with their
results read by `τz`, the results of `σr` read by `τz`, its run tokens and its rest slot.  Nothing is
said of the tables. -/
structure RoundPool (τz : Zr → Z) (σr : Cfg 𝔸 S W Fml Zr) (σ : Cfg 𝔸 S W Fml Z) : Prop where
  /-- the threads -/
  pool : ∀ t, σ.pool.val t =
    (σr.pool.val t).map fun e => (Tree.bind e.1 fun z => Tree.ret (τz z), e.2)
  /-- the results -/
  out : ∀ t, σ.out.val t = (σr.out.val t).map fun e => (τz e.1, e.2)
  /-- the run tokens -/
  tok : σ.tok = σr.tok
  /-- the rest slot -/
  rest : σ.rest = σr.rest

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- The state of the liberal environment with no stand-in that is not made. -/
def LibSt.noFree {Q : Type u} (o : LibSt 𝔸 S W Fml Y Q) : LibSt 𝔸 S W Fml Y Q :=
  ⟨o.pool, o.prod, o.env, ∅, o.priv⟩

/-- The state of the rest layer over the state of the liberal environment with no stand-in that is
not made. -/
def LzSt.noFree {Q : Type u} (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)) :
    LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q) :=
  ⟨x.pool, x.prod, (LibSt.noFree x.env), x.wait, x.priv, x.bound, x.seen, x.park⟩

/-- The environment of the real run: the liberal environment of `E`, which takes the results of the
round and goes on with `d`. -/
abbrev Env.goOn (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) :
    SSA.Pool.Env 𝔸 W Fml Zr :=
  (SSA.SC.Pool.Env.liberal M sem E F).resume M sem d fun x => F x.env

instance Env.goOnMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop)
    (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) : MulAction (FinPerm 𝔸) (Env.goOn M sem E F d).Q :=
  Env.resumeMulAction M sem (SSA.SC.Pool.Env.liberal M sem E F) d fun x => F x.env

/-- **The relation of (S3).**  `r` is a state of the real run: the names known, the pool `σr` of the
round, and the state of the environment that goes on (the pool `ρ` of the rest, a product, the state
`o` of the liberal environment).  `l` is a state of the lazy run.  `θ` renames the real side (the names
that the real run makes may be names that the lazy side has: its stand-ins); `pre` is the stand-ins
that are not bound, each with the name that it stands for; `gh` is the ghost of the way back; `x` is
the state of the rest layer. -/
structure FwdAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y)
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) : Prop where
  /-- the renaming fixes the names had for good -/
  fixG : ∀ a ∈ G, θ a = a
  /-- the lazy state is a state of the rest layer: no middle state of a binding -/
  st : l.2.2 = Sum.inl x
  /-- the state of the liberal environment is the real one, renamed -/
  env : x.env = θ • r.2.2.2.2
  /-- the pool of the round: its threads, its results, its run tokens, its rest slot -/
  round : RoundPool τz (θ • r.2.1) l.2.1
  /-- the stand-ins of `pre` are not bound, and the lazy environment has not seen the names that
  they stand for -/
  proph : Proph pre x
  /-- every stand-in that is not bound stands for a name -/
  every : ∀ w ∈ x.wait, ∃ u, (w, u) ∈ pre
  /-- the real rest: the threads, the run tokens and the results of the lazy rest with each stand-in
  renamed to the name that it stands for; its rest slot is that of the lazy rest without the tokens
  parked -/
  rest : BackPool (bdPerm pre) l.2.1 x (θ • r.2.2.1)
  /-- the real table: an entry of the own table of the lazy rest, renamed, if the rest made it or if
  it is a private copy of a lock that is free; elsewhere the table of the lazy pool, without the
  entries whose cell is parked -/
  tbl : BackTbl (bdPerm pre) ∅ l.2.1 x ((θ • r.2.2.1).withTbl (θ • r.2.1).toTbl)
  /-- the real rest has no table of its own: its entries are in the table of the pool -/
  restTbl : r.2.2.1.toTbl = Tbl.nil
  /-- every private copy of a lock that is free could not be put yet: the label of its `release`
  names a stand-in that is not bound, or one of the liberal environment that is not made -/
  dirty : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val ℓ = some (R, .free p) →
    ℓ ∉ x.priv →
    ¬ Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x.wait ∪ x.env.free)
  /-- and every private copy of a thread that has stopped: the label of its `stop` names one -/
  dirtyTh : ∀ (a : 𝔸) (Q : Fml) (p : Part 𝔸 W Fml), x.pool.th.val a = some (Q, .stopped p) →
    a ∉ x.priv →
    ¬ Disjoint (MvLbl.node (.stop a p) : MvLbl 𝔸 W Fml Z).names (x.wait ∪ x.env.free)
  /-- a state of the model that joins with the part that the real environment shows, renamed, joins
  with the part that the lazy environment shows: what a thread of the pool does beside the first it
  does beside the second.  (The clause of `LzBackT` on the two parts, the other way.  The two are the
  products of the parts of the rest, which differ by the bindings to come.) -/
  heap : ∀ h z : W, Join h (θ • r.2.2.2.1).1 z → ∃ z', Join h x.shown.1 z'
  /-- the invariants of the lazy side, **read with no stand-in of the liberal environment that is not
  made**: the pool of the round of `c` may name one (the pool of a stage is the rest of the stage
  before, renamed by the bindings to come), so the clauses that say that the pool has no such name
  (`PreStart.conf`, `BackInv.conf`) hold of the stand-ins of the rest only.  Before the result of the
  round is taken: the lazy state has no thread of the rest, and has what the first state of the way
  back asks (`PreStart`).  After: the invariants of the source of the way back (`BackInv`) -/
  phase : (∃ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x = LzSt.start S Y g x.env sn ∧
      PreStart M sem E G Rs F l.1 l.2.1 g (LibSt.noFree x.env) sn) ∨
    BackInv (Q := E.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
      ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (E.part x.env.env)
  /-- what the invariants say of the stand-ins of the liberal environment that are not made, without
  the pool: the old threads and the state of `E` have none -/
  libFree : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x.env.pool ∧ Supports (↑s : Set 𝔸) x.env.env ∧
    Disjoint s x.env.free
  /-- the lazy side has no token at one -/
  tkFree : Disjoint (tkn x.prod) x.env.free
  /-- no name had for good is one -/
  gFree : Disjoint G x.env.free
  /-- the names of the lazy side are known -/
  knownL : Known (Env.lazyOf M sem E G Rs F) l.1 l.2.1 l.2.2
  /-- the names of the real side are known -/
  knownR : Known (Env.goOn M sem E F d) r.1 r.2.1 r.2.2
  /-- the lazy pool fits -/
  fitL : Fits sem l.2.1 x.shown
  /-- the real pool fits -/
  fitR : Fits sem r.2.1 ((Env.goOn M sem E F d).part r.2.2)

/-- **A transition leaves the real table as it is at the private copies** ((S4), at one transition).
`σr` and `σr'` are the real pool before and after. -/
def CopyKept {Q : Type u} (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y Q)
    (σr σr' : Cfg 𝔸 S W Fml Zr) : Prop :=
  (∀ ℓ ∈ x.pool.lk.dom \ x.priv,
    (θ • σr').lk.val (bdPerm pre ℓ) = (θ • σr).lk.val (bdPerm pre ℓ)) ∧
  ∀ a ∈ x.pool.th.dom \ x.priv,
    (θ • σr').th.val (bdPerm pre a) = (θ • σr).th.val (bdPerm pre a)

/-- **The hypotheses of (S3)**: those of the way back; the moves of `E` say that they come to know
only the names that they make (`E` is tight); the marking, the reading of the results, the tree that
goes on and the results that are good are kept by the permutations that fix the names had for good;
and a good result may go on, in the lazy environment, as the real tree with any renaming of the
names that the result does not show. -/
structure FwdHyp (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    Prop where
  /-- the hypotheses of the way back -/
  back : BackHyp M sem E fz own G
  /-- `E` is tight -/
  tight : ∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
    E.move q B N l acc q' → N = B
  /-- the marking -/
  fEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)
  /-- the reading of the results -/
  tEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, τz (π • z) = π • τz z
  /-- the tree that goes on -/
  dEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, d (π • z) = π • d z
  /-- the results that are good -/
  jEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z p, Jr z p → Jr (π • z) (π • p)
  /-- a good result goes on as the real tree, with the names that it does not show renamed -/
  res : ∀ (z : Zr) (p : Part 𝔸 W Fml) (π : FinPerm 𝔸), Jr z p →
    (∀ a ∈ G ∪ supp (𝔸 := 𝔸) (τz z) ∪ supp (𝔸 := 𝔸) p, π a = a) → Rs (τz z) p (π • d z)

/-- **What is to be shown at the first state of a stage**: the pool of the round beside the liberal
environment that goes on, with no thread of the rest, and the pool of the round read by `τz` beside
the lazy environment at the state with no thread of the rest, are in the relation, if the lazy state
has what the first state of the way back asks, read with no stand-in of the liberal environment that
is not made; the old threads, the state of `E`, the tokens of the part shown and the names had for
good have none; and the names of the two sides are known.  For the proof see `fwdStartOk` in `PoolLazyFwdStart`. -/
def FwdStartOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  ∀ (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml Zr) (σ : Cfg 𝔸 S W Fml Z) (g : Part 𝔸 W Fml)
    (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
    RoundPool τz σr σ → σr.toTbl = σ.toTbl → PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn →
    Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn)) →
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
      Disjoint s o.free) →
    Disjoint (tkn g) o.free → Disjoint G o.free →
    Fits sem σ g →
    Known (Env.goOn M sem E F d) D σr
      ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
    FwdAt M sem E own G Rs F τz d 1 [] ⟨∅⟩ (LzSt.start S Y g o sn)
      (D, σr, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
      (D, σ, Sum.inl (LzSt.start S Y g o sn))

/-- **What is to be shown of a step of the real pool of the round**: the lazy pool has one step, the
state of the lazy environment stays, and the states after are in the relation, at a renaming and a
ghost that may have changed.  The step leaves the real table as it is at the private copies ((S4));
the actions of the lazy pool are safe; and once the result of the round is taken the real pool has
no result after the step.  A proposition: it is not proved. -/
def FwdStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F τz d θ pre gh x r l →
    (sys M sem (Env.goOn M sem E F d)).step r r' →
    CopyKept θ pre x r.2.1 r'.2.1 → SafeActs M l.2.1 →
    ((∀ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x ≠ LzSt.start S Y g x.env sn) →
      r'.2.1.out = FMap.empty) →
    ∃ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
      (l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' ∧ l'.2.2 = l.2.2 ∧
      FwdAt M sem E own G Rs F τz d θ' pre gh' x r' l'

/-- **What is to be shown of a move of the real environment that goes on** (a step of a thread of the
rest, the move in which the rest goes on from the result of the round, a step of an old thread, a move
of `E`): the lazy environment has a move with the same mark, and after it moves that are not marked
(the second half of a binding, and the private copies that can be put), to a state of the rest layer
in the relation with the state after.  A move that is no step of a thread of the rest leaves the real
table as it is at the private copies ((S4)); what a thread of the rest is given (the part that it
takes from the table, the result that it goes on from) names no stand-in of the liberal environment
that is not made (the same debt); the results of the real pool are good; the real rest
has no result after the move (the thread of the loop stays in the pool); and once the result of the
round is taken the real pool has no result after the move.  A proposition: it is not proved. -/
def FwdMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x r l →
    (sys M sem (Env.goOn M sem E F d)).move r acc r' →
    ((∀ (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr),
        ¬ RsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) d r.2.2 B N lb r'.2.2) →
      CopyKept θ pre x r.2.1 r'.2.1) →
    (∀ (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr),
        RsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) d r.2.2 B N lb r'.2.2 →
      Disjoint (lb.given.map θ.toEmbedding) x.env.free) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), r.2.1.out.val s = some (z, p) → Jr z p) →
    r'.2.2.1.out = FMap.empty →
    ((∀ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x ≠ LzSt.start S Y g x.env sn) →
      r'.2.1.out = FMap.empty) →
    ∃ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
      (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s ∧
      Relation.ReflTransGen
        (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' ∧
      FwdAt M sem E own G Rs F τz d θ' pre' gh' x' r' l'

end

end SSA.Vc314fd3e.SC.Pool
