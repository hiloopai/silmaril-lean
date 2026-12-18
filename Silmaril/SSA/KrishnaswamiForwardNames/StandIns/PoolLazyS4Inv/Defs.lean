module

public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Inv.Thms
public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Frame.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4.Thms
public import Silmaril.SSA.KrishnaswamiPoolColours.Thread.PoolColours.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdStart.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4Inv.lean
   Revision 96c4f21acce798cf04d904aef15fc5d696b0917c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V96c4f21a.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk)
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp)
open _root_.SSA.SC.Pool (Rd Colours Rounds)
open _root_.SSA.V79f482db.SC.Pool (sdDark)
open _root_.SSA.Vc314fd3e.SC.Pool (sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool
open scoped Pointwise ProdAlg

section Inv

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

/-- **(I1), for one round: the opaque lazy reading.**  The real state of the reading is the reading
`e.2` of the round read beside the environment of the round; it is in the relation of (S3), at the
environment of the round, with the lazy state; the lazy state with its sides is reached by a run of
the system with the sides from the start of the round; and the reading has no stand-in of its liberal
environment that is not made. -/
structure OLOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (own : W → Finset 𝔸)
    (G : Finset 𝔸) (F : E.Q → Prop) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (t : 𝔸)
    (e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) (O : OLRd M sem E G F c τ Jr) : Prop where
  /-- the real state is the reading of the round, read beside the environment of the round -/
  real : OpaqueRd M sem F c e.2 O.r
  /-- the relation of (S3) at the environment of the round -/
  fwd : FwdAt M sem (SSA.V79f482db.SC.Pool.Env.roundEnv M sem E F) own G (roundRs G c τ Jr) (roundF M sem E F)
    (Sum.map id τ) (Tree.go c) O.θ O.pre O.gh O.x O.r O.l
  /-- the lazy state is reached from the start of the round, with the sides -/
  run : (sdSys M sem
      (Env.lazyOf M sem (SSA.V79f482db.SC.Pool.Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F))).Reach
    (olStart M sem G F c τ Jr t e.1 O.sn) (O.l, O.PL, O.PT)
  /-- the opaque reading has no stand-in of its liberal environment that is not made -/
  free : O.x.env.free = ∅
  /-- the renaming fixes the names known at the start of the round -/
  fixD : ∀ a ∈ e.1.D, O.θ a = a
  /-- the names known at the start of the round are known in the real state of the reading -/
  startD : e.1.D ⊆ O.r.1

/-- **A name that the round may not give** (`n ∉ K`, "The seventeenth pass", 4): some set with the
names of the tree of `c'` at the start of the round, of the part, of the thread and of its run token
has not `n`, `n` is known at the start of the round (`GivenChainOk` asks it), and the lazy run of
the opaque reading is a run in which no step of the pool takes a part that names `n` from the side of
the environment (`sdDark`).  `n` is a name of the lazy side of the reading. -/
def NotGiven (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (G : Finset 𝔸) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (t : 𝔸)
    (e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) (O : OLRd M sem E G F c τ Jr) (n : 𝔸) : Prop :=
  ∃ sp : Finset 𝔸, Supports (↑sp : Set 𝔸) (c' (τ e.1.x)) ∧ supp (𝔸 := 𝔸) e.1.p ⊆ sp ∧ t ∈ sp ∧
    supp (𝔸 := 𝔸) e.1.o ⊆ sp ∧ n ∉ sp ∧ n ∈ e.1.D ∧
    (sdDark M sem
      (Env.lazyOf M sem (SSA.V79f482db.SC.Pool.Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F)) n).Reach
      (olStart M sem G F c τ Jr t e.1 O.sn) (O.l, O.PL, O.PT)

/-- **(I4), as restated: no chain of takes from the part of what is not the rest reaches a private
copy that is read.**  `σ` is the lazy pool of the round, `gL` the part of the liberal environment, `x`
the state of the rest layer.  `g₀` is the product of the parts of the threads, the run tokens, the
results and the rest slot of `σ` with `gL`: all that is not the rest of the round and is no entry of
the table.  After any chain of takes from `g₀` on the table of `σ` (with no fit: `g₀` is not the part
of an environment of `σ`), the part reached has no token at a private copy of a lock that is free in
the own table.  (Of a private copy of a thread the invariant says that there is none:
`S4At.thPriv`.)  So no thread of the pool of the round, no old
thread, no thread of an earlier family and not `E` can take such a copy in the real table, now or after
takes that it can do; with the empty chain this gives `CopyKept` at the next transition. -/
def NoExp {X Q : Type u} (sem : Fml → Set (Part 𝔸 W Fml)) (σ : Cfg 𝔸 S W Fml X)
    (gL : Part 𝔸 W Fml) (x : LzSt 𝔸 S W Fml Y Q) : Prop :=
  ∀ (g₀ g' : Part 𝔸 W Fml) (σ' : Cfg 𝔸 S W Fml X),
    BigJoin (σ.part gL) (σ.slots.filter fun i => slotOwn i) g₀ → RawChain sem σ g₀ σ' g' →
    ∀ ℓ ∈ x.pool.lk.dom \ x.priv, (∀ e, x.pool.lk.val ℓ = some e → e.2.isHeld = false) →
      ℓ ∉ tkn g'

/-- **The invariant of (S4), at the thread `t` of the loop, a state `u` of the pool of the loop beside
the liberal environment, and the list `Ls` of the rounds begun, each with its opaque lazy reading.**
`θ`, `pre`, `x`, `r`, `l` are those of the lazy reading of the stage (`FwdAt` at `E`), in which the
stand-ins of the liberal environment that are not made (`V := x.env.free`) are hidden from the rest. -/
structure S4At (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (sd : Finset 𝔸) (t : 𝔸) (ot : Option Fml)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × OLRd M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) : Prop where
  /-- the names of the loops are had for good -/
  sdG : sd ⊆ G
  /-- the rounds begun, with their readings beside the liberal environment that goes on; the names
  known at first are those had for good -/
  rounds : Rounds M sem (SSA.SC.Pool.Env.liberal M sem E F) c (fun q => F q.env)
    (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u (Ls.map Prod.fst)
  /-- the colours: each thread is of the family of one round -/
  colours : Colours t u (Ls.map Prod.fst)
  /-- the real state of the stage is the reading of the first round begun; or it is one step of the
  real system after that reading, with a result in the outbox of the pool of the round (the `ret` of
  the thread of the loop: a reading has no result, `FRelOf`), and then no later round is begun (the
  opaque reading of the round lags by the `ret`, until the `cont`) -/
  head : ∃ p ∈ Ls.head?, r = p.1.2 ∨
    (Ls.tail = [] ∧ r.2.1.out ≠ FMap.empty ∧
      (sys M sem (Env.goOn M sem E F (Tree.go c))).step p.1.2 r)
  /-- (I1): every round begun has an opaque lazy reading -/
  i1 : ∀ p ∈ Ls, OLOk M sem own G F c τ Jr t p.1 p.2
  /-- (I1), the cut: the threads of the real rest of the reading of a round are the threads of the
  pools of the rounds after it -/
  later : ∀ (L₁ L₂ : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × OLRd M sem E G F c τ Jr))
    (p : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × OLRd M sem E G F c τ Jr),
    Ls = L₁ ++ p :: L₂ →
    ∀ s : 𝔸, s ∈ p.2.r.2.2.1.pool.dom ↔ ∃ p' ∈ L₂, s ∈ p'.1.2.2.1.pool.dom
  /-- (I2): a name that a stand-in of the opaque reading of a round stands for is not one that a
  later round may give -/
  i2 : Ls.Pairwise fun pj pi => ∀ n w : 𝔸, (w, pj.2.θ n) ∈ pj.2.pre →
    NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pi.2.θ n)
  /-- (I2), for the lazy reading of the stage and the rounds after the first -/
  i2k : ∀ pi ∈ Ls.tail, ∀ n w : 𝔸, (w, θ n) ∈ pre →
    NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pi.2.θ n)
  /-- (I3): a stand-in of the liberal environment that is not made is not a name that a round may
  give -/
  i3 : ∀ pi ∈ Ls, ∀ n : 𝔸, θ n ∈ x.env.free →
    NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pi.2.θ n)
  /-- (I4), for the opaque reading of each round -/
  i4 : ∀ p ∈ Ls, NoExp sem p.2.l.2.1
    ((SSA.SC.Pool.Env.liberal M sem (SSA.V79f482db.SC.Pool.Env.roundEnv M sem E F) (roundF M sem E F)).part p.2.x.env) p.2.x
  /-- (I4), for the lazy reading of the stage -/
  i4k : NoExp sem l.2.1 ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) x
  /-- (I5): an entry of a lock of the real table whose part names a stand-in of the liberal
  environment that is not made has a witness in the PL set of some round -/
  i5 : ∀ (ℓ n : 𝔸), ∀ e, r.2.1.lk.val ℓ = some e →
    n ∈ supp (𝔸 := 𝔸) e.2.part → θ n ∈ x.env.free → ∃ p ∈ Ls, p.2.θ ℓ ∈ p.2.PL
  /-- (I5), for the entries of the threads -/
  i5t : ∀ (a n : 𝔸), ∀ e, r.2.1.th.val a = some e →
    n ∈ supp (𝔸 := 𝔸) e.2.part → θ n ∈ x.env.free → ∃ p ∈ Ls, p.2.θ a ∈ p.2.PT
  /-- (I6): a private copy of a lock that is free in the own table of the opaque reading of a round
  has a witness in the PL set of a later round.  The real name of the copy `ℓ` is
  `θ⁻¹ (bdPerm pre ℓ)` (`BackTbl.lk`) -/
  i6 : ∀ (L₁ L₂ : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × OLRd M sem E G F c τ Jr))
    (p : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × OLRd M sem E G F c τ Jr),
    Ls = L₁ ++ p :: L₂ → ∀ ℓ ∈ p.2.x.pool.lk.dom \ p.2.x.priv,
    (∀ e, p.2.x.pool.lk.val ℓ = some e → e.2.isHeld = false) →
    ∃ p' ∈ L₂, p'.2.θ (p.2.θ⁻¹ (bdPerm p.2.pre ℓ)) ∈ p'.2.PL
  /-- (I6), for the lazy reading of the stage: by a step of the pool of a round after the first -/
  i6k : ∀ ℓ ∈ x.pool.lk.dom \ x.priv, (∀ e, x.pool.lk.val ℓ = some e → e.2.isHeld = false) →
    ∃ p' ∈ Ls.tail, p'.2.θ (θ⁻¹ (bdPerm pre ℓ)) ∈ p'.2.PL
  /-- no private copy of a thread: every entry of a thread of the own table of the rest is one that
  the rest made (with the empty postcondition of a `stop` no valid run stops the thread of the loop) -/
  thPriv : x.pool.th.dom ⊆ x.priv
  /-- and so for the opaque reading of each round -/
  thPrivR : ∀ p ∈ Ls, p.2.x.pool.th.dom ⊆ p.2.x.priv

/-- **The invariant of (S4)** at a real state and a lazy state of a stage: `S4At` at some thread of
the loop, some state of the pool of the loop and some list of rounds begun with their opaque
readings. -/
def S4Inv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (sd : Finset 𝔸) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  ∃ (t : 𝔸) (ot : Option Fml)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × OLRd M sem E G F c τ Jr)),
    S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x r l

end Inv

section Keep

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

/-- **(S4): what is to be shown.**  The hypotheses are those of `FwdRunOk` (the last: a result that is
valid for a round has `Jr`, which the `cont` of an opaque reading asks).  Then:

* *the first states.*  At a first state of a stage (the hypotheses of `FwdStartOk`, and `StageOk`)
  the invariant holds.
* *a step of the real pool*, from a state of the relation of (S3) with the invariant, with the
  hypotheses that `FwdRunOk` keeps: it leaves the real table as it is at the private copies that are
  read (`CopyKept`: what (S3) on a step asks of (S4)); and the invariant holds at every lazy state
  after a step of the lazy pool that is in the relation with the real state after, at a renaming
  that agrees with the one before.
* *a move of the real environment*, taken apart as in `FwdMoveOk`: the two hypotheses that (S3) on a
  move asks of (S4) hold (`CopyKept` and the hypothesis on what the pool gives, for a move of the
  liberal environment; the hypothesis on a take, for a step of a thread of the rest and the `cont`);
  and the invariant holds at every lazy state after lazy moves that is in the relation with the real
  state after.

A proposition: it is not proved.  `FwdRunOk` follows from it (`fwdRunOk_of`). -/
def S4KeepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Y ⊕ A' → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  FwdHyp M sem E fz own G Rs F (Sum.map id τ) (Tree.go c) Jr →
  PEHyp M sem own →
  GivenChainOk (X := Y ⊕ A') M sem (fun _ => ∅) own →
  (∀ (E' : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E'.Q] (G' : Finset 𝔸)
      (Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F' : E'.Q → Prop)
      (Jr' : Y ⊕ A → Part 𝔸 W Fml → Prop),
      FwdStepOk M sem E' fz own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr' ∧
      FwdMoveOk M sem E' fz own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr') →
  UnifHypR M sem J J' sd c c' τ →
  (∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) →
  (∀ (D : Finset 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), G ⊆ D →
    (z, p) ∈ sumPost Set.univ (J D) → Jr z p) →
  (∀ (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (σ : Cfg 𝔸 S W Fml (Y ⊕ A'))
      (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
    RoundPool (Sum.map id τ) σr σ → σr.toTbl = σ.toTbl →
    PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn →
    Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn)) →
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
      Disjoint s o.free) →
    Disjoint (tkn g) o.free → Disjoint G o.free →
    Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) o.free →
    (∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) o.free) → o.free ⊆ sn → Fits sem σ g →
    g = (SSA.SC.Pool.Env.liberal M sem E F).part o →
    Known (Env.goOn M sem E F (Tree.go c)) D σr
      ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
    StageOk M sem J sd G c c' τ D σr g o →
    S4Inv M sem E own G Rs F Jr J c c' τ sd 1 [] (LzSt.start S Y g o sn)
      (D, σr, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
      (D, σ, Sum.inl (LzSt.start S Y g o sn))) ∧
  (∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l →
    S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x r l →
    (sys M sem (Env.goOn M sem E F (Tree.go c))).step r r' → SafeActs M l.2.1 →
    (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    CopyKept θ pre x r.2.1 r'.2.1 ∧
    ∀ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
      (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' → l'.2.2 = l.2.2 →
      (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) →
      FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ' pre gh' x r' l' →
      S4Inv M sem E own G Rs F Jr J c c' τ sd θ' pre x r' l') ∧
  (∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
      (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
      (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l →
    S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    (∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
        BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) q B N l₀ acc q' →
      CopyKept θ pre x σr σr' ∧ Disjoint (θ • lb).given x.env.free) ∧
    (∀ lz : MvLbl 𝔸 W Fml (Y ⊕ A'),
        RsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) (Tree.go c) q B N lb q' → TakesOut pre x (θ • lb) →
        LRel (fun (z : Y ⊕ A) (z' : Y ⊕ A') => z' = Sum.map id τ z) (θ • lb) lz →
      Disjoint lz.given x.env.free) ∧
    ∀ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
      (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s →
      Relation.ReflTransGen
        (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' →
      (∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a) →
      FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ' pre' gh' x'
        (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l' →
      S4Inv M sem E own G Rs F Jr J c c' τ sd θ' pre' x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l')

end Keep

end SSA.V96c4f21a.SC.Pool
