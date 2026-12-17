module

public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Frame.Thms
public import Silmaril.SSA.KrishnaswamiPoolColours.Thread.PoolColours.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyS4.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdStart.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4Inv.lean
   Revision cf4d43945702a529c117269f94400e52b738a116. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Vcf4d4394.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd Colours RStart Rounds)
open _root_.SSA.Ve2a996fe.SC.Pool (LzSt BkGh tkn SafeActs Env.lazyOf PreStart)
open _root_.SSA.Vc314fd3e.SC.Pool (FwdHyp PEHyp RoundPool sdSys Env.goOn Env.tight_move)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)
open _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk sdDark CopyKept Env.roundEnv)
open _root_.SSA.V0ec8184a.SC.Pool (FwdAt FwdStepOk fwdStartOk FwdMoveOk FwdRunOk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- The marking of the environment of a round: that of `E`, at the state of `E` in it. -/
def roundF (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) : (Env.roundEnv M sem E F).Q → Prop :=
  fun q => F (q.2.2 : LibSt 𝔸 S W Fml Y E.Q).env

/-- **The least relation of the results that go on** that `FwdHyp.res` allows: a good result goes on,
in the lazy environment, as the real tree with any renaming of the names that the result does not
show. -/
def resLeast (G : Finset 𝔸) (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y)
    (Jr : Zr → Part 𝔸 W Fml → Prop) :
    Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop :=
  fun z' p u => ∃ (z : Zr) (π : FinPerm 𝔸), Jr z p ∧ z' = τz z ∧
    (∀ a ∈ G ∪ supp (𝔸 := 𝔸) (τz z) ∪ supp (𝔸 := 𝔸) p, π a = a) ∧ u = π • d z

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

/-- The relation of the results that go on of the opaque reading of a round. -/
abbrev roundRs (G : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) :
    Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop :=
  resLeast G (Sum.map id τ) (Tree.go c) Jr

/-- **The data of the opaque lazy reading of a round**: the renaming, the stand-ins, the ghost and the
state of the rest layer of `FwdAt`; the real state, read beside the environment of the round; the lazy
state; the sides of the lazy run (the entries that a step of the pool of the round changed last);
the names seen at the start. -/
structure OLRd (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) : Type u where
  /-- the renaming -/
  θ : FinPerm 𝔸
  /-- the stand-ins that are not bound, with the names that they stand for -/
  pre : List (𝔸 × 𝔸)
  /-- the ghost -/
  gh : BkGh 𝔸
  /-- the state of the rest layer -/
  x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y (Env.roundEnv M sem E F).Q)
  /-- the real state, read beside the environment of the round -/
  r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
    (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q
  /-- the lazy state -/
  l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
    (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F)).Q
  /-- the locks that a step of the pool of the round changed last -/
  PL : Finset 𝔸
  /-- the threads whose entry a step of the pool of the round changed last -/
  PT : Finset 𝔸
  /-- the names seen at the start -/
  sn : Finset 𝔸

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

/-- **A reading of a round beside the liberal environment that goes on, read beside the environment
of the round** (the cut of "The seventeenth pass", 3, on states).  `v` is a reading of the round as
`Rounds` has it: the pool of the round, and beside it all the other threads of the loop, with their
product, and the state of the liberal environment.  The threads beside are cut in two (`Split`):
the real rest `ρ` (the families of the later rounds) and the pool `B` of the environment of the round
(the families of the earlier rounds), whose product over the part of the liberal environment is
`gB`.  The opaque state has the pool of the round as it is; the real rest; the same product; and the
liberal environment of the environment of the round at its start state: no old thread, no stand-in.
It knows names that `v` knows. -/
def OpaqueRd (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q) : Prop :=
  ∃ (ρ B : Cfg 𝔸 S W Fml Y) (gB : Part 𝔸 W Fml),
    Split v.2.2.1 ρ B ∧
    BigJoin (B.part ((SSA.SC.Pool.Env.liberal M sem E F).part v.2.2.2.2)) B.slots gB ∧
    r.1 ⊆ v.1 ∧ r.2.1 = v.2.1 ∧
    r.2.2 = (ρ, v.2.2.2.1,
      LibSt.start S Y gB ((B, gB, v.2.2.2.2) : (Env.roundEnv M sem E F).Q))

/-- **The first state of the lazy run of the opaque reading of a round**, with the sides empty: the
pool of the one thread at the round of `c` read by `τ`, beside the lazy environment of the environment
of the round at the start state.  `s` is the start of the round as `Rounds` has it: its state of the
environment that goes on (all the other threads, their product, the state of the liberal environment)
is a state of the environment of the round. -/
noncomputable def olStart (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (G : Finset 𝔸) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (t : 𝔸)
    (s : RStart 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) (sn : Finset 𝔸) :
    (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
      (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F)).Q) ×
      Finset 𝔸 × Finset 𝔸 :=
  ((s.D, Cfg.one s.T t (Tree.bind (c s.x) (Tree.rmap τ)) s.p s.o,
    Sum.inl (LzSt.start S Y s.rest.2.1
      (LibSt.start S Y s.rest.2.1 (s.rest : (Env.roundEnv M sem E F).Q)) sn)), ∅, ∅)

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
  fwd : FwdAt M sem (Env.roundEnv M sem E F) own G (roundRs G c τ Jr) (roundF M sem E F)
    (Sum.map id τ) (Tree.go c) O.θ O.pre O.gh O.x O.r O.l
  /-- the lazy state is reached from the start of the round, with the sides -/
  run : (sdSys M sem
      (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F))).Reach
    (olStart M sem G F c τ Jr t e.1 O.sn) (O.l, O.PL, O.PT)
  /-- the opaque reading has no stand-in of its liberal environment that is not made -/
  free : O.x.env.free = ∅

/-- **A name that the round may not give** (`n ∉ K`, "The seventeenth pass", 4): some set with the
names of the tree of `c'` at the start of the round, of the part, of the thread and of its run token
has not `n`, and the lazy run of the opaque reading is a run in which no step of the pool takes a
part that names `n` from the side of the environment (`sdDark`).  `n` is a name of the lazy side of
the reading. -/
def NotGiven (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (G : Finset 𝔸) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (t : 𝔸)
    (e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) (O : OLRd M sem E G F c τ Jr) (n : 𝔸) : Prop :=
  ∃ sp : Finset 𝔸, Supports (↑sp : Set 𝔸) (c' (τ e.1.x)) ∧ supp (𝔸 := 𝔸) e.1.p ⊆ sp ∧ t ∈ sp ∧
    supp (𝔸 := 𝔸) e.1.o ⊆ sp ∧ n ∉ sp ∧
    (sdDark M sem
      (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F)) n).Reach
      (olStart M sem G F c τ Jr t e.1 O.sn) (O.l, O.PL, O.PT)

/-- The slots of a pool that are not entries of its table: the threads, the run tokens, the results,
the rest slot and the environment. -/
def slotOwn : Slot 𝔸 → Bool
  | .lock _ => false
  | .ent _ => false
  | _ => true

/-- **(I4), as restated: no chain of takes from the part of what is not the rest reaches a private
copy that is read.**  `σ` is the lazy pool of the round, `gL` the part of the liberal environment, `x`
the state of the rest layer.  `g₀` is the product of the parts of the threads, the run tokens, the
results and the rest slot of `σ` with `gL`: all that is not the rest of the round and is no entry of
the table.  After any chain of takes from `g₀` on the table of `σ` (with no fit: `g₀` is not the part
of an environment of `σ`), the part reached has no token at a private copy of a lock that is free in
the own table, and none at a private copy of a thread.  So no thread of the pool of the round, no old
thread, no thread of an earlier family and not `E` can take such a copy in the real table, now or after
takes that it can do; with the empty chain this gives `CopyKept` at the next transition. -/
def NoExp {X Q : Type u} (sem : Fml → Set (Part 𝔸 W Fml)) (σ : Cfg 𝔸 S W Fml X)
    (gL : Part 𝔸 W Fml) (x : LzSt 𝔸 S W Fml Y Q) : Prop :=
  ∀ (g₀ g' : Part 𝔸 W Fml) (σ' : Cfg 𝔸 S W Fml X),
    BigJoin (σ.part gL) (σ.slots.filter fun i => slotOwn i) g₀ → RawChain sem σ g₀ σ' g' →
    (∀ ℓ ∈ x.pool.lk.dom \ x.priv, (∀ e, x.pool.lk.val ℓ = some e → e.2.isHeld = false) →
      ℓ ∉ tkn g') ∧
    ∀ a ∈ x.pool.th.dom \ x.priv, a ∉ tkn g'

/-- **The invariant of (S4), at the thread `t` of the loop, a state `u` of the pool of the loop beside
the liberal environment, and the list `Ls` of the rounds begun, each with its opaque lazy reading.**
`θ`, `pre`, `x`, `r`, `l` are those of the lazy reading of the stage (`FwdAt` at `E`), in which the
stand-ins of the liberal environment that are not made (`V := x.env.free`) are hidden from the rest. -/
structure S4At (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (t : 𝔸) (ot : Option Fml) (D₀ : Finset 𝔸)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × OLRd M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) : Prop where
  /-- the rounds begun, with their readings beside the liberal environment that goes on -/
  rounds : Rounds M sem (SSA.SC.Pool.Env.liberal M sem E F) c (fun q => F q.env)
    (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot D₀ u (Ls.map Prod.fst)
  /-- the colours: each thread is of the family of one round -/
  colours : Colours t u (Ls.map Prod.fst)
  /-- the real state of the stage is the reading of the first round begun -/
  head : ∃ p ∈ Ls.head?, r = p.1.2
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
    ((SSA.SC.Pool.Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part p.2.x.env) p.2.x
  /-- (I4), for the lazy reading of the stage -/
  i4k : NoExp sem l.2.1 ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) x
  /-- (I5): an entry of a lock of the real table whose part names a stand-in of the liberal
  environment that is not made was changed last by a step of the pool of some round -/
  i5 : ∀ (ℓ n : 𝔸), ∀ e, r.2.1.lk.val ℓ = some e →
    n ∈ supp (𝔸 := 𝔸) e.2.part → θ n ∈ x.env.free → ∃ p ∈ Ls, p.2.θ ℓ ∈ p.2.PL
  /-- (I5), for the entries of the threads -/
  i5t : ∀ (a n : 𝔸), ∀ e, r.2.1.th.val a = some e →
    n ∈ supp (𝔸 := 𝔸) e.2.part → θ n ∈ x.env.free → ∃ p ∈ Ls, p.2.θ a ∈ p.2.PT

/-- **The invariant of (S4)** at a real state and a lazy state of a stage: `S4At` at some thread of
the loop, some state of the pool of the loop and some list of rounds begun with their opaque
readings. -/
def S4Inv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  ∃ (t : 𝔸) (ot : Option Fml) (D₀ : Finset 𝔸)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × OLRd M sem E G F c τ Jr)),
    S4At M sem E own G Rs F Jr J c c' τ t ot D₀ u Ls θ pre x r l

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

/-- **(S4): what is to be shown.**  The hypotheses are those of `FwdRunOk`.  Then:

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
  (∀ (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (σ : Cfg 𝔸 S W Fml (Y ⊕ A'))
      (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
    RoundPool (Sum.map id τ) σr σ → σr.toTbl = σ.toTbl →
    PreStart M sem E G Rs F D σ g (SSA.Vc314fd3e.SC.Pool.LibSt.noFree o) sn →
    Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn)) →
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
      Disjoint s o.free) →
    Disjoint (tkn g) o.free → Disjoint G o.free → Fits sem σ g →
    g = (SSA.SC.Pool.Env.liberal M sem E F).part o →
    Known (Env.goOn M sem E F (Tree.go c)) D σr
      ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
    StageOk M sem J sd G c c' τ D σr g o →
    S4Inv M sem E own G Rs F Jr J c c' τ 1 [] (LzSt.start S Y g o sn)
      (D, σr, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
      (D, σ, Sum.inl (LzSt.start S Y g o sn))) ∧
  (∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l →
    S4Inv M sem E own G Rs F Jr J c c' τ θ pre x r l →
    (sys M sem (Env.goOn M sem E F (Tree.go c))).step r r' → SafeActs M l.2.1 →
    (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    CopyKept θ pre x r.2.1 r'.2.1 ∧
    ∀ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
      (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' → l'.2.2 = l.2.2 →
      (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) →
      FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ' pre gh' x r' l' →
      S4Inv M sem E own G Rs F Jr J c c' τ θ' pre x r' l') ∧
  (∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
      (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
      (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l →
    S4Inv M sem E own G Rs F Jr J c c' τ θ pre x (D, σr, q) l →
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
      S4Inv M sem E own G Rs F Jr J c c' τ θ' pre' x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l')

end

end SSA.Vcf4d4394.SC.Pool
