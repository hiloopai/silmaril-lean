module

public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwd.lean
   Revision e4af7af9c2c80e8a1127c424e6398732ed3f78bd. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Ve4af7af9.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- The slots of the table and of the environment: those that the pool of the round and its reading
by `τz` do not share with the other side. -/
def slotTblEnv : Slot 𝔸 → Bool
  | .lock _ => true
  | .ent _ => true
  | .env => true
  | _ => false

/-- **A take that the own table does not answer**: the label, with its names as the lazy side has
them after the bindings to come, is that of a result that goes on; or of an `acquire` or a `destroy`
of a lock that has no entry in the own table, or a private copy that is held (which is not read); or
of a `join` of a thread that has no entry in the own table. -/
def TakesOut {Q : Type u} [MulAction (FinPerm 𝔸) Q] (pre : List (𝔸 × 𝔸))
    (x : LzSt 𝔸 S W Fml Y Q) : MvLbl 𝔸 W Fml Zr → Prop
  | .cont _ _ _ _ => True
  | .node (.acquire ℓ _) => ∀ e, (bdPerm pre • x.pool).lk.val ℓ = some e →
      ℓ ∉ x.priv ∧ e.2.isHeld = true
  | .node (.destroy ℓ _) => ∀ e, (bdPerm pre • x.pool).lk.val ℓ = some e →
      ℓ ∉ x.priv ∧ e.2.isHeld = true
  | .node (.join a _) => a ∉ (bdPerm pre • x.pool).th.dom
  | _ => False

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
  names a stand-in that is not bound, or one of the liberal environment that is not made; or its
  part has the cell of a private copy of a lock (shown as held, so the part is no sub-part of the
  part shown), or a token that is parked -/
  dirty : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val ℓ = some (R, .free p) →
    ℓ ∉ x.priv →
    ¬ Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x.wait ∪ x.env.free) ∨
    ¬ Disjoint p.2.2.1.dom (x.pool.lk.dom \ x.priv) ∨ ¬ Disjoint (tkn p) (tkn x.park)
  /-- and every private copy of a thread that has stopped: the label of its `stop` names one -/
  dirtyTh : ∀ (a : 𝔸) (Q : Fml) (p : Part 𝔸 W Fml), x.pool.th.val a = some (Q, .stopped p) →
    a ∉ x.priv →
    ¬ Disjoint (MvLbl.node (.stop a p) : MvLbl 𝔸 W Fml Z).names (x.wait ∪ x.env.free)
  /-- a state of the model that joins with the real table and the part that the real environment
  shows, renamed, joins with the lazy table and the part that the lazy environment shows: `er` and
  `el` are the products of the slots of the table and of the environment, on the two sides.  The two
  sides divide the heap differently between the table and the part shown (an entry that the rest
  made is in the real table and in the lazy own table), so the two are compared with their tables.
  The other slots are the same on the two sides (`round`); so this is the frame of a thread of the
  pool at an action of the model.  (The clause of `LzBackT` on the two parts, the other way.) -/
  heap : ∀ er el : Part 𝔸 W Fml,
    BigJoin ((θ • r.2.1).part (θ • r.2.2.2.1))
      ((θ • r.2.1).slots.filter fun i => slotTblEnv i) er →
    BigJoin (l.2.1.part x.shown) (l.2.1.slots.filter fun i => slotTblEnv i) el →
    ∀ h z : W, Join h er.1 z → ∃ z', Join h el.1 z'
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
table as it is at the private copies ((S4)); what a thread of the rest is given by a take that the
own table does not answer (`TakesOut`: the result that it goes on from, the part of an entry of the
table of the pool) names no stand-in of the liberal environment that is not made (the same debt: both
are given inside the induction on the run, from `GivenTakenOk` with the transition as the probe); the
results of the real pool are good; the real rest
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
        RsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) d r.2.2 B N lb r'.2.2 → TakesOut pre x (θ • lb) →
      Disjoint (θ • lb).given x.env.free) →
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

-- Generate the match equations in the module that owns the definitions.
attribute [local simp] slotTblEnv TakesOut

end SSA.Ve4af7af9.SC.Pool
