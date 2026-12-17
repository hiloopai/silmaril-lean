module

public import Silmaril.SSA.KrishnaswamiForwardS4.Thread.PoolLazyFwd.Shared.Defs
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolSidesPE.Thms
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolTight.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4.lean
   Revision 79f482db6a92dbb0509b36a24a5344ffa65aabf9. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V79f482db.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- The label of a take from the table: an `acquire`, a `destroy`, a `join`. -/
def IsTake : MvLbl 𝔸 W Fml X → Prop
  | .node (.acquire _ _) => True
  | .node (.destroy _ _) => True
  | .node (.join _ _) => True
  | _ => False

/-- **A chain of takes** by an environment from the table of a pool: from the pool `σ` and the part `g`
of the environment, with the sides `PL`, `PT`, to `σ'`, `g'`, `PL'`, `PT'`.  Each take is a move of the
pool (`Move`) after which the pool fits, and takes the entry that it changes off the side of the pool.
The environment gets the tokens of the part that it takes, and may take with them. -/
inductive TakeChain (sem : Fml → Set (Part 𝔸 W Fml)) :
    Cfg 𝔸 S W Fml X → Part 𝔸 W Fml → Finset 𝔸 → Finset 𝔸 →
      Cfg 𝔸 S W Fml X → Part 𝔸 W Fml → Finset 𝔸 → Finset 𝔸 → Prop
  | nil {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {PL PT : Finset 𝔸} :
      TakeChain sem σ g PL PT σ g PL PT
  | cons {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g₁ g₂ : Part 𝔸 W Fml} {PL PT PL₁ PT₁ PL₂ PT₂ : Finset 𝔸}
      {l : MvLbl 𝔸 W Fml X} :
      IsTake l → Move sem σ g l σ₁ g₁ → Fits sem σ₁ g₁ →
      (∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∧ σ₁.lk.val ℓ = σ.lk.val ℓ) →
      (∀ a, a ∈ PT₁ ↔ a ∈ PT ∧ σ₁.th.val a = σ.th.val a) →
      TakeChain sem σ₁ g₁ PL₁ PT₁ σ₂ g₂ PL₂ PT₂ → TakeChain sem σ g PL PT σ₂ g₂ PL₂ PT₂

/-- **A step that takes no part that names `u` from the side of the environment**: an entry that is
not on the side of the pool and that the step changes kept a part that has not `u`. -/
def StepDark {Q : Type u} (u : 𝔸)
    (v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) × Finset 𝔸 × Finset 𝔸) : Prop :=
  (∀ ℓ, ℓ ∉ v.2.1 → v'.1.2.1.lk.val ℓ ≠ v.1.2.1.lk.val ℓ →
    ∀ e, v.1.2.1.lk.val ℓ = some e → u ∉ supp (𝔸 := 𝔸) e.2.part) ∧
  ∀ a, a ∉ v.2.2 → v'.1.2.1.th.val a ≠ v.1.2.1.th.val a →
    ∀ e, v.1.2.1.th.val a = some e → u ∉ supp (𝔸 := 𝔸) e.2.part

/-- **The system with the sides, with the steps of the pool that take no part that names `u` from the
side of the environment.**  Its moves are all the moves. -/
def sdDark (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (L : SSA.Pool.Env 𝔸 W Fml X) (u : 𝔸) :
    Sys ((Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸) where
  step v v' := (sdSys M sem L).step v v' ∧ StepDark u v v'
  move v acc v' := (sdSys M sem L).move v acc v'
  bot v := v.1.2.1.AtBot

/-- **What the premise gives at a round, with a chain of probes: what is to be shown.**  `c ≤ c'` on
runs.  A set `s` with the names of the tree of `c'`, of the part, of the id and of the run token has
not the name `u`, which is known at the start.  After a run of the pool of `c` beside an environment
with names `L`, in which no step of the pool takes a part that names `u` from the side of the
environment: no chain of takes by an environment from the last state, followed by one more move that
takes from the side of the pool as it is after the chain (an entry, or the result), gives `u`.  The
takes of the chain and the last move are no moves of `L`: they are records put after the history of the
run, and the script of those histories is in order.  From (PE) in the form with `u` known (`PEOkKn`,
`PoolSidesPEKnown.lean`) and `LeR.given_named`: `probe_false` (`PoolSidesPEGiven.lean`) is this
statement at a script, for a run in the cut of (PE) and no chain.  A proposition: it is not proved. -/
def GivenChainOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (own : W → Finset 𝔸) : Prop :=
  PEHyp M sem own →
  ∀ (L : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) L.Q] (D₀ D : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (T : Tbl 𝔸 W Fml) (t : 𝔸)
    (o : Option Fml) (q : L.Q) (s : Finset 𝔸) (u : 𝔸) (D₁ : Finset 𝔸)
    (σ₁ σ₂ σ₃ : Cfg 𝔸 S W Fml X) (q₁ : L.Q) (g₂ g₃ : Part 𝔸 W Fml)
    (PL PT PL₂ PT₂ : Finset 𝔸) (l : MvLbl 𝔸 W Fml X),
    LeR M sem Sp D₀ c c' p → D₀ ⊆ D → Start L D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (L.part q) →
    Supports (↑s : Set 𝔸) c' → supp (𝔸 := 𝔸) p ⊆ s → t ∈ s → supp (𝔸 := 𝔸) o ⊆ s →
    u ∈ D → u ∉ s →
    (sdDark M sem L u).Reach ((D, Cfg.one T t c p o, q), ∅, ∅) ((D₁, σ₁, q₁), PL, PT) →
    TakeChain sem σ₁ (L.part q₁) PL PT σ₂ g₂ PL₂ PT₂ →
    Move sem σ₂ g₂ l σ₃ g₃ → Fits sem σ₃ g₃ → TakesPool PL₂ PT₂ l → u ∉ l.given

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

/-- **The environment of a round of the rest**: the liberal environment of `E` with a pool beside it
(the threads of the families of the earlier rounds), with tight moves.  A state is the pool beside, a
product, and the state of the liberal environment.  The threads of the pool beside act on the table of
the pool of the round by their labels.  One type for all the rounds: only the state differs. -/
abbrev Env.roundEnv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) : SSA.Pool.Env 𝔸 W Fml Y :=
  Env.tight (SSA.Pool.Env.beside M sem (SSA.SC.Pool.Env.liberal M sem E F) fun x => F x.env)

/-- **What the first state of a stage has**, beside the hypotheses of `FwdStartOk`.  The pool of the
round is the one thread `t` at `c a`, with the part `p` of the invariant; the names of the loops are
had for good and those had for good are known; the pool fits, and its run token may be stopped with.
And the side of `c'`: some support of the pool of `c' (τ a)`, with the same table, part and run token,
has no stand-in of the liberal environment that is not made.  (So the table, the part, the id and
`τ a` name none; `a` may.) -/
structure StageOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) {E : SSA.Pool.Env 𝔸 W Fml Y}
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd G : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (g : Part 𝔸 W Fml)
    (o : LibSt 𝔸 S W Fml Y E.Q) : Prop where
  /-- the names of the loops are had for good -/
  sdG : sd ⊆ G
  /-- the names had for good are known -/
  gD : G ⊆ D
  /-- the pool of the round is one thread at `c a`, from its invariant, and the pool of `c' (τ a)`
  has no stand-in that is not made -/
  one : ∃ (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml) (ot : Option Fml),
    σr = Cfg.one T t (c a) p ot ∧ (a, p) ∈ J D ∧
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) ∧
    t ∈ D ∧ StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) ot ∧
    ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (Cfg.one T t (c' (τ a)) p ot) ∧ Disjoint s o.free
  /-- the pool fits -/
  fit : Fits sem σr g

end

end SSA.V79f482db.SC.Pool
