module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSafe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolNom.Thms
public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolEnv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# What a pool shows beside an environment (lab-assertions-monad.md 4.4, 4.5)

* `Env`: an environment.  It has states, each with the part of the environment, and moves.  A
  move has the names that it makes, the names that are known after it, its label, and a mark.  A
  trace of 4.4 is an environment with one move from each state.
* `Env.Named E G`: `E` is an environment with names (model 5.10), and those it has for good are in `G`.  The
  permutations act on its states, and one that fixes `G` commutes with the parts and the moves.  A
  move invents no name: the state after it, and its label, have the names of the state before,
  those that the move makes, and those that the pool gives in the move (`MvLbl.given`).  The id of a
  thread that a node of the environment forks, and the lock that a node makes (`MvLbl.made`), are
  among the names that the move makes: so they avoid the names known.
* `EStep`, `EMove`: a step of a pool beside an environment, and a move of the environment beside
  the pool.  The pool fits before, and after a move.  The names that a step or a move makes avoid
  the names known and the names of the state.  After it the names of the state before are known.
* `sys M sem E`: the system of a pool beside `E`.  Its states are the names known, the pool, and the
  state of `E`.
* `Ends`, `Covers`, `DivAt`, `Infs`: what a pool shows beside `E`.  `Ends` is `E(e)` of 4.4: the table, the
  outbox and the rest of a run that ends with no thread, with the state of the environment.
  `Covers` is `A(e)` for a finite `e`.  `DivAt` is `D(e)`.  `Infs` is `A(e)` for an infinite `e`: a run with
  infinitely many marked moves.
* `Cfg.one T t c p o`: the pool of the one thread `t`, with the tree `c` and the part `p`, and with the run
  token `run(t, Q)` if `o` is `some Q`.
* `SafeRet M sem D c p`: `c` is safe with `p`, with the split determined, and does not stop its thread.
* `Known E D σ q`: the names of a state are known: `E` has names with those it has for good in `D`, and `D`
  supports the pool and the state of `E`.  `Start E D T t p q`: the same for the pool of one thread, without
  its tree.  `Known.step`, `Known.move`, `Known.reach`: after a step or a move the names of the whole state
  are known.
* `StopOk`, `ShowsLeS`, `LeS`, `EquivS`: `c ≤ c'` and `c ≃ c'` at the part `p`, when the names `s` are known, for a
  thread that may stop with a part of `Sp`: beside every environment with names, from a state
  whose names are known.  `ShowsLe`, `Le`, `Equiv`: for a thread that does not stop.  `ShowsLeS.mono`,
  `LeS.mono`, `Le.mono`, `Equiv.mono`: the order when some names are known gives the order when more are.
* `Good.mono`, `EStep.good`, `EMove.good`, `Good.reach`: a good pool stays good along a run.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-- An environment: what is beside a pool.  A state has the part of the environment.  A move
has the names that it makes, the names that are known after it, its label, a mark, and the
state after. -/
structure Env (𝔸 W Fml X : Type u) : Type (u + 1) where
  /-- its states -/
  Q : Type u
  /-- the part of the environment at a state -/
  part : Q → Part 𝔸 W Fml
  /-- a move -/
  move : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Bool → Q → Prop

/-- A thread of the pool is at `⊥`. -/
def Cfg.AtBot (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∃ t p, σ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p)

/-- The run token of the one thread `t`, if it has one. -/
def tokOne (t : 𝔸) : Option Fml → FMap 𝔸 Fml
  | none => FMap.empty
  | some Q => FMap.single t Q

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem tokOne_val_self (t : 𝔸) (o : Option Fml) : (tokOne t o).val t = o := by
  cases o with
  | none => rfl
  | some Q => exact FMap.val_single_self t Q

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem tokOne_val_of_ne {t s : 𝔸} (h : s ≠ t) (o : Option Fml) : (tokOne t o).val s = none := by
  cases o with
  | none => rfl
  | some Q => exact FMap.val_single_of_ne h Q

/-- The pool of the one thread `t`, with the tree `c` and the part `p`, and with the run token
`run(t, Q)` if `o` is `some Q`: the table `T`, nothing in the outbox, and nothing in the rest. -/
def Cfg.one (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml)
    (o : Option Fml) : Cfg 𝔸 S W Fml X :=
  ⟨T, FMap.single t (c, p), tokOne t o, FMap.empty, emp⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-! ## Steps and moves beside an environment -/

/-- A step of a pool beside an environment whose states have the parts `part`.  The pool fits.
The names that the step makes avoid the names known and the names of the state; after it the
names of the state before are known, and the names that the thread has learnt. -/
inductive EStep {Q : Type u} (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (part : Q → Part 𝔸 W Fml) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × Q → Prop
  | mk {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : Q} {t : 𝔸} {B N : Finset 𝔸}
      {z : Part 𝔸 W Fml} :
      FitsAt sem σ (part q) z → Step M sem σ (part q) t B N σ' → Disjoint B (D ∪ supp z.1) →
      EStep M sem part (D, σ, q) (D ∪ N ∪ supp z.1, σ', q)

/-- A move of the environment beside a pool.  The pool fits before and after.  The names that
the move makes avoid the names known and the names of the state. -/
inductive EMove {Q : Type u} (sem : Fml → Set (Part 𝔸 W Fml)) (part : Q → Part 𝔸 W Fml)
    (mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × Q → Prop
  | mk {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q q' : Q} {B N : Finset 𝔸}
      {l : MvLbl 𝔸 W Fml X} {z : Part 𝔸 W Fml} :
      FitsAt sem σ (part q) z → mv q B N l q' → Move sem σ (part q) l σ' (part q') →
      Fits sem σ' (part q') → Disjoint B (D ∪ supp z.1) →
      EMove sem part mv (D, σ, q) (D ∪ N ∪ supp z.1, σ', q')

/-- The system of a pool beside the environment `E`.  A state has the names known, the pool, and
the state of `E`. -/
def sys (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) :
    Sys (Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) where
  step := EStep M sem E.part
  move s acc s' := EMove sem E.part (fun q B N l q' => E.move q B N l acc q') s s'
  bot s := s.2.1.AtBot

/-! ## Environments with names -/

/-- An environment with names (model 5.10).  The permutations act on its states.  One that fixes `G`
commutes with the parts and the moves.  The names that a move makes are known after it.  A move
invents no name: the state after it, and its label, have the names of the state before, those
that the move makes, and those that the pool gives in the move.  The id that a `fork` of the
environment makes, and the lock that a `newlock` makes, are among the names that the move
makes. -/
structure Env.Named (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) : Prop where
  /-- the part is equivariant -/
  part : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, E.part (π • q) = π • E.part q
  /-- the moves are equivariant -/
  move : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q B N l acc q', E.move q B N l acc q' →
    E.move (π • q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) acc (π • q')
  /-- the names that a move makes are known after it -/
  known : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N
  /-- a move invents no name -/
  made : ∀ (s : Finset 𝔸) q B N l acc q', G ⊆ s → Supports (↑s : Set 𝔸) q →
    E.move q B N l acc q' →
      Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) q' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l
  /-- the id of a thread, or the lock, that a node makes is among the names that the move
  makes -/
  fresh : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B

/-- The names of a pool beside `E` are known: `E` has names, those that it has for good are in `D`, and
`D` supports the pool and the state of `E`. -/
structure Known (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml X) (q : E.Q) : Prop where
  /-- the environment has names -/
  env : E.Named D
  /-- the names of the pool -/
  pool : Supports (↑D : Set 𝔸) σ
  /-- the names of the state of the environment -/
  state : Supports (↑D : Set 𝔸) q

/-- The names of the pool of one thread beside `E` are known, but for its tree: `E` has names, and
`D` has the id of the thread, the names of its part and those of the formula of its run token, and
supports the table and the state of `E`. -/
structure Start (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸)
    (T : Tbl 𝔸 W Fml) (t : 𝔸) (p : Part 𝔸 W Fml) (o : Option Fml) (q : E.Q) : Prop where
  /-- the environment has names -/
  env : E.Named D
  /-- the id of the thread -/
  id : t ∈ D
  /-- the names of the table -/
  tbl : Supports (↑D : Set 𝔸) T
  /-- the names of the part -/
  part : supp p ⊆ D
  /-- the names of the formula of the run token -/
  tok : ∀ Q, o = some Q → supp Q ⊆ D
  /-- the names of the state of the environment -/
  state : Supports (↑D : Set 𝔸) q

/-! ## What a pool shows -/

section Shows

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)

/-- `E(e)`: a run from the pool `σ`, beside `E` at `q`, ends with no thread, at the pool `σ'`, which
has the table, the outbox and the rest, with `E` at `q'`. -/
def Ends (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q : E.Q) (σ' : Cfg 𝔸 S W Fml X) (q' : E.Q) :
    Prop :=
  σ'.pool.dom = ∅ ∧ ∃ D', (sys M sem E).Reach (D, σ, q) (D', σ', q')

/-- `A(e)` for a finite `e`: a run comes to the state `q'` of `E`. -/
def Covers (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q q' : E.Q) : Prop :=
  ∃ D' σ', (sys M sem E).Reach (D, σ, q) (D', σ', q')

/-- `D(e)`: a run comes to the state `q'` of `E`, and then the pool goes on for ever with no move of
`E`, or has a thread at `⊥`. -/
def DivAt (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q q' : E.Q) : Prop :=
  ∃ D' σ', (sys M sem E).Reach (D, σ, q) (D', σ', q') ∧ (sys M sem E).Div (D', σ', q')

/-- `A(e)` for an infinite `e`: a run makes infinitely many marked moves of `E`. -/
def Infs (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q : E.Q) : Prop :=
  (sys M sem E).Inf (D, σ, q)

end Shows

/-! ## The order -/

section Order

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- `c` is safe with the part `p`, with the split determined, knowing `D`, for any result, and it
does not stop its thread: nothing is allowed at `stop`. -/
def SafeRet (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D c p

/-- A part of `Sp` is a part that the thread may leave at `stop`, by its run token: with the token
`run(t, Q)` it is a part of `Q`, and with no run token there is none: the thread does not stop. -/
def StopOk (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) : Option Fml → Prop
  | some Q => ∀ D, Sp D ⊆ sem Q
  | none => ∀ D, Sp D = ∅

/-- What the pool of `c` shows, the pool of `c'` shows, when the names `s` are known: beside every
environment with names that the pool fits, from a state whose names are known, for every id `t`,
every table `T`, and every run token, or none, by which the thread may stop with a part of `Sp`. -/
structure ShowsLeS (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop where
  /-- `E` -/
  ends : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ σ' q',
      Ends M sem E D (Cfg.one T t c p o) q σ' q' → Ends M sem E D (Cfg.one T t c' p o) q σ' q'
  /-- `A`, for a finite trace -/
  covers : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ q',
      Covers M sem E D (Cfg.one T t c p o) q q' → Covers M sem E D (Cfg.one T t c' p o) q q'
  /-- `D` -/
  divAt : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ q',
      DivAt M sem E D (Cfg.one T t c p o) q q' → DivAt M sem E D (Cfg.one T t c' p o) q q'
  /-- `A`, for an infinite trace -/
  infs : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) →
      Infs M sem E D (Cfg.one T t c p o) q → Infs M sem E D (Cfg.one T t c' p o) q

/-- What the pool of `c` shows, the pool of `c'` shows, for a thread that does not stop. -/
abbrev ShowsLe (D : Finset 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ShowsLeS M sem (fun _ => ∅) D c c' p

/-- `c ≤ c'` at the part `p`, when the names `D` are known, for a thread that may stop with a part of
`Sp`: both are safe with `p`, for any result and for `Sp` at `stop`, and what the pool of `c` shows, the
pool of `c'` shows. -/
structure LeS (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop where
  /-- `c` is safe -/
  safe : M.SafeD sem (fun _ => Set.univ) Sp D c p
  /-- `c'` is safe -/
  safe' : M.SafeD sem (fun _ => Set.univ) Sp D c' p
  /-- the pool of `c'` shows what the pool of `c` shows -/
  shows : ShowsLeS M sem Sp D c c' p

/-- `c ≤ c'` at the part `p`, knowing `D`: both are safe with `p` and do not stop their thread, and
what the pool of `c` shows, the pool of `c'` shows. -/
abbrev Le (D : Finset 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  LeS M sem (fun _ => ∅) D c c' p

/-- `c ≃ c'` at the part `p`, knowing `D`, for a thread that may stop with a part of `Sp`: the two
pools show the same. -/
def EquivS (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  LeS M sem Sp D c c' p ∧ LeS M sem Sp D c' c p

/-- `c ≃ c'` at the part `p`, knowing `D`: the two pools show the same. -/
abbrev Equiv (D : Finset 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  EquivS M sem (fun _ => ∅) D c c' p

end Order

end Pool

end SSA
