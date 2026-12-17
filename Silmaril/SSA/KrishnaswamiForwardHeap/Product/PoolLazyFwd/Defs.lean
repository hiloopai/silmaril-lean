module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepHeap.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwd.lean
   Revision 0ec8184ae625698120b233cec0121f25175dee98. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V0ec8184a.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The heaps of the two sides, from the invariants of the lazy side and the clauses `proph`,
`rest`, `tbl`, `restTbl`, `prodR` of `FwdAt`**, after the result of the round is taken (a
proposition; the later proof is at 30ccd958, with fewer premises).  `σa` is the real pool of the round renamed
by `θ`, `ρa` the real rest renamed, `ga` the real product renamed, which is the product of the parts
of `ρa` with the part of the liberal environment.

It is the computation of `back_heap_eq` read the other way: with `π := bdPerm pre`, the real side is
`π • X · Y` and the lazy side `X · Y'` where `X` is the parts of the own table, of the threads of the
lazy rest and its rest slot, `Y` the common entries of the two tables with the part of the liberal
environment, and `Y'` is `Y` with parts `emp` at the entries that the own table overrides or that are
parked; `π` fixes what `X` owns (`noOwn`, `seenProd`, `Proph.seen`), and (V) gives the clause; a slot
of `A` is a common entry, or `env` with the two parts equal.  It is used at the state after a move, to
show that the lazy pool fits there.  The hypotheses on the model are fields of `BackHyp`: (W1), (V),
and four facts of `own` (kept by the permutations; within the support; of a part of a join; of a
join). -/
def FwdHeapInv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop) : Prop :=
  NomSepAlg.W1 𝔸 W → ValSwap own →
  (∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding) →
  (∀ h : W, own h ⊆ supp h) → (∀ a b c : W, Join a b c → own a ⊆ own c) →
  (∀ a b c : W, Join a b c → own c ⊆ own a ∪ own b) →
  ∀ (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸) (D : Finset 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (σa : Cfg 𝔸 S W Fml Zr)
    (σl : Cfg 𝔸 S W Fml Z) (ρa : Cfg 𝔸 S W Fml Y) (ga : Part 𝔸 W Fml),
    Proph pre x → BackPool (bdPerm pre) σl x ρa →
    BackTbl (bdPerm pre) ∅ σl x (ρa.withTbl σa.toTbl) → ρa.toTbl = Tbl.nil →
    BackInv (Q := E.Q) sem own G gh D σl (LzSt.noFree x) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env) →
    BigJoin (ρa.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) ρa.slots ga →
    HeapRel σa ga σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x)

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
  /-- the names of the real state, renamed, are known on the lazy side: some finite set inside the
  names known on the real side supports the real pool and the real state of the environment, and the
  images of its names are known on the lazy side.  (Not every name known on the real side: a real
  transition may say known any finite set of fresh names, and the lazy side cannot follow.) -/
  names : ∃ s : Finset 𝔸, s ⊆ r.1 ∧ Supports (↑s : Set 𝔸) r.2.1 ∧ Supports (↑s : Set 𝔸) r.2.2 ∧
    ∀ a ∈ s, θ a ∈ l.1
  /-- the real rest has no result: the thread of the loop stays in the pool -/
  restOut : r.2.2.1.out = FMap.empty
  /-- the names had for good are known on the real side (so no real transition makes one) -/
  gKnown : G ⊆ r.1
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
  names a stand-in that is not bound, or one of the liberal environment that is not made; or its
  part has the cell of a private copy of a lock that is free in the own table (the cell is shown as
  held and the part has it not held, so the part is no sub-part of the part shown; a copy that is
  held does not count: its cell is held in the part too, and the release can be done on the table of
  the pool), or a token that is parked -/
  dirty : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val ℓ = some (R, .free p) →
    ℓ ∉ x.priv →
    ¬ Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x.wait ∪ x.env.free) ∨
    (∃ (ℓ' : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), ℓ' ∈ p.2.2.1.dom ∧ ℓ' ∉ x.priv ∧
      x.pool.lk.val ℓ' = some (R', .free p')) ∨
    ¬ Disjoint (tkn p) (tkn x.park)
  /-- and every private copy of a thread that has stopped: the label of its `stop` names one -/
  dirtyTh : ∀ (a : 𝔸) (Q : Fml) (p : Part 𝔸 W Fml), x.pool.th.val a = some (Q, .stopped p) →
    a ∉ x.priv →
    ¬ Disjoint (MvLbl.node (.stop a p) : MvLbl 𝔸 W Fml Z).names (x.wait ∪ x.env.free)
  /-- the real product: the product in the state of the real environment is that of the parts of
  the real rest over the part of the liberal environment (the invariant of a pool beside an
  environment: every move of `Env.resume` gives it after, and a step of the pool of the round keeps
  the state of the environment).  With it the clause on the heaps of the two sides, which was a clause
  here, is a consequence (`FwdHeapInv`), and no token of the real product is at a stand-in of the
  liberal environment that is not made. -/
  prodR : BigJoin (r.2.2.1.part ((SSA.SC.Pool.Env.liberal M sem E F).part r.2.2.2.2)) r.2.2.1.slots r.2.2.2.1
  /-- the invariants of the lazy side, **read with no stand-in of the liberal environment that is not
  made**: the pool of the round of `c` may name one (the pool of a stage is the rest of the stage
  before, renamed by the bindings to come), so the clauses that say that the pool has no such name
  (`PreStart.conf`, `BackInv.conf`) hold of the stand-ins of the rest only.  The phase is read off the
  real state.  Before the result of the round is taken the pool of the real rest has no thread: the
  lazy state is a start state, the part that it shows is the part of the liberal environment, and it
  has what the first state of the way back asks (`PreStart`).  After, the pool of the real rest has a
  thread: the pool of the round has no result, and the invariants of the source of the way back hold
  (`BackInv`) -/
  phase : (r.2.2.1.pool = FMap.empty ∧
      ∃ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x = LzSt.start S Y g x.env sn ∧
        g = (SSA.SC.Pool.Env.liberal M sem E F).part x.env ∧
        PreStart M sem E G Rs F l.1 l.2.1 g (LibSt.noFree x.env) sn) ∨
    (r.2.2.1.pool ≠ FMap.empty ∧ r.2.1.out = FMap.empty ∧
      BackInv (Q := E.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
        ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (E.part x.env.env))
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
  fitL : Fits sem l.2.1 (SSA.Ve2a996fe.SC.Pool.LzSt.shown x)
  /-- the real pool fits -/
  fitR : Fits sem r.2.1 ((Env.goOn M sem E F d).part r.2.2)

/-- **What is to be shown at the first state of a stage**: the pool of the round beside the liberal
environment that goes on, with no thread of the rest, and the pool of the round read by `τz` beside
the lazy environment at the state with no thread of the rest, are in the relation, if the lazy state
has what the first state of the way back asks, read with no stand-in of the liberal environment that
is not made; the old threads, the state of `E`, the tokens of the part shown and the names had for
good have none; and the names of the two sides are known.  See `fwdStartOk`. -/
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
    Fits sem σ g → g = (SSA.SC.Pool.Env.liberal M sem E F).part o →
    Known (Env.goOn M sem E F d) D σr
      ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
    FwdAt M sem E own G Rs F τz d 1 [] ⟨∅⟩ (LzSt.start S Y g o sn)
      (D, σr, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
      (D, σ, Sum.inl (LzSt.start S Y g o sn))

/-- **What is to be shown of a step of the real pool of the round**: the lazy pool has one step, the
state of the lazy environment stays, and the states after are in the relation, at a renaming and a
ghost that may have changed.  The step leaves the real table as it is at the private copies ((S4));
the actions of the lazy pool are safe; and if the pool of the real rest has a thread (the result of
the round is taken) the real pool has no result after the step.  See `fwdStepOk`. -/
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
    (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    ∃ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
      (l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' ∧ l'.2.2 = l.2.2 ∧
      (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧
      FwdAt M sem E own G Rs F τz d θ' pre gh' x r' l'

/-- **What a move of the real environment has on the lazy side**: the lazy environment has a move
with the same mark, and after it moves that are not marked (the second half of a binding, and the
private copies that can be put), to a state of the rest layer in the relation with the real state
after, at a renaming that agrees with the one before at each name of `D` (the names known before)
whose image the lazy side knows before. -/
def FwdMoveTo (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (θ : FinPerm 𝔸) (D : Finset 𝔸)
    (acc : Bool) (r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  ∃ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
    (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s ∧
    Relation.ReflTransGen
      (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' ∧
    (∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a) ∧
    FwdAt M sem E own G Rs F τz d θ' pre' gh' x' r' l'

/-- **What is to be shown of a move of the real environment that goes on** (a step of a thread of the
rest, the move in which the rest goes on from the result of the round, a step of an old thread, a move
of `E`): `FwdMoveTo`.  The move is taken apart (the fields of `EMove`: the names known `D`, the two
pools, the two states of the environment, the names `B` and `N`, the label `lb`, the witness `z` of
the fit), since the two hypotheses on it are at its label, and two states do not fix the label of a
move between them.  If the move is, at `lb`, a move of the liberal environment with the pool of the
rest beside it (`BsEnv`: a move of `E`, a step of an old thread, the take of a result of the rest),
it leaves the real table as it is at the private copies that are read (`CopyKept`), and what the
pool gives in it names no stand-in of the liberal environment that is not made (an old thread or `E`
could else take such a name from the pool, which may name it, and `libFree` would fail).  If it is, at
`lb`, a step of a thread of the rest or the `cont` (`RsThr`): what the thread is given by a take that
the own table does not answer (`TakesOut`: the result that it goes on from, the part of an entry of
the table of the pool) names no stand-in of the liberal environment that is not made, the label being
read at the type `Z` of the lazy side (of a result that goes on only what `τz` shows is given: the
half that it drops may name such a stand-in, and the lazy rest then names it too).  Both are given by
(S4) (`FwdRunOk`, `PoolLazyS4.lean`).  The results of the real pool are good; the real rest has no
result after the move (the thread of the loop stays in the pool); and if the pool of the real rest
has a thread before the move it has one after, and then the real pool has no result after the move.  A proposition: it is not proved; it follows from
its three cases (`FwdMoveEnvOk`, `FwdMoveThrOk`, `FwdMoveContOk`). -/
def FwdMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F d).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
        BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q' →
      CopyKept θ pre x σr σr' ∧ Disjoint (θ • lb).given x.env.free) →
    (∀ lz : MvLbl 𝔸 W Fml Z,
        RsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) d q B N lb q' → TakesOut pre x (θ • lb) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • lb) lz →
      Disjoint lz.given x.env.free) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

/-- **The case of `FwdMoveOk` of a move of the liberal environment with the pool of the rest beside
it** (`BsEnv`: a move of `E`, a step of an old thread, the take of a result of the rest).  `CopyKept`
is a hypothesis, and so is that what the pool gives in the move names no stand-in of the liberal
environment that is not made.  A proposition: it is not proved. -/
def FwdMoveEnvOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → LRel NoRes lb l₀ → BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    CopyKept θ pre x σr σr' → Disjoint (θ • lb).given x.env.free →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

/-- **The case of `FwdMoveOk` of a step of a thread of the rest** (`BsThr`, at a label that is no
`cont`).  What the thread is given by a take that the own table does not answer names no stand-in of
the liberal environment that is not made.  A proposition: it is not proved. -/
def FwdMoveThrOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → LRel NoRes lb l₀ → BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ q' →
    (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ lz : MvLbl 𝔸 W Fml Z, TakesOut pre x (θ • lb) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • lb) lz →
      Disjoint lz.given x.env.free) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

/-- **The case of `FwdMoveOk` of the move in which the rest goes on from the result of the round**
(`RsThr.resume`: the label is a `cont`, and the result `zz` goes on as the thread `d zz` of the pool
of the rest).  The result, read at the type `Z`, with its part, the id of its thread and its run
token, names no stand-in of the liberal environment that is not made.  See `fwdMoveContOk`. -/
def FwdMoveContOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E fz own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (s : 𝔸) (zz : Zr) (rp : Part 𝔸 W Fml) (ot : Option Fml) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z →
    RsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) d q B N (.cont s zz rp ot) q' →
    (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 (.cont s zz rp ot) σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ lz : MvLbl 𝔸 W Fml Z,
        TakesOut pre x (θ • (.cont s zz rp ot : MvLbl 𝔸 W Fml Zr)) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • (.cont s zz rp ot : MvLbl 𝔸 W Fml Zr)) lz →
      Disjoint lz.given x.env.free) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

end

end SSA.V0ec8184a.SC.Pool
