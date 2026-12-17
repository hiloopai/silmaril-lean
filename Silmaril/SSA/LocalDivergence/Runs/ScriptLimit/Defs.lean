module

public import Silmaril.SSA.LocalDivergence.Runs.ObserverWorld.Thms
public import Silmaril.SSA.PoolScripts.Replay.Thms

/-!
# Script cuts for feedback on the standard SC heap

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.ScriptLimit

open Nom Pool SepAlg
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

abbrev Owned (A : Type) [DecidableEq A] [Infinite A] := Part A (Heap A) (thr A).Fml

abbrev Core (A : Type) [DecidableEq A] [Infinite A] (Y : Type) :=
  PoolScripts.Core A (model A).sig (Heap A) (thr A).Fml Y

abbrev World (E : Pool.Env A (Heap A) (thr A).Fml Y) := PoolScripts.Whole (model A).sig E

abbrev Peers (E : Pool.Env A (Heap A) (thr A).Fml Y) := PoolScripts.Side (model A).sig E

/-- The names here are an upper bound. The actual scheduler can
reserve fewer names. The pool and observer must match exactly. -/
structure Site (E : Pool.Env A (Heap A) (thr A).Fml Y) (X : Type) where
  names : Finset A
  pool : Cfg A (model A).sig (Heap A) (thr A).Fml Y
  state : E.Q
  root : A
  input : X
  part : Owned A

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

def Site.represents (v : Site E X) (s : World E) : Prop :=
  s.1 ⊆ v.names ∧ s.2.1 = v.pool ∧ s.2.2 = v.state

/-- Install a single open round with the same table, token and part. -/
noncomputable def Site.single (v : Site E X) (u : (thr A).Tr (Y ⊕ Z)) : Core A (Y ⊕ Z) :=
  (v.names, Cfg.one v.pool.toTbl v.root u v.part (v.pool.tok.val v.root))

/-- The parent at a cut has the projected input. None of the
other threads need have terminated. -/
structure Entry (sc : Finset A) (J : Set (X × Owned A)) (d : Z → (thr A).Tr (Y ⊕ Z))
    (τ : X → Z) (v : Site E X) : Prop where
  base : sc ⊆ v.names
  input : supp v.input ⊆ v.names
  member : (v.input, v.part) ∈ J
  head : v.pool.pool.val v.root = some (Tree.dagger d (τ v.input), v.part)
  known : Known E v.names v.pool v.state
  fit : Fits (thr A).sem v.pool (E.part v.state)

/-- A visible test of a batch, finite or infinite. A suffix after
the cut can constrain which children and resources survive. -/
structure Query (v : Site E X) (Z : Type) [Nominal A Z] where
  rounds : ℕ
  word : PoolScripts.Script A (Heap A) (thr A).Fml (Y ⊕ Z)
  visible : PoolScripts.Visible word v.names
  length : (∃ n, ∀ i, word.active i ↔ i < n) ∨ ∀ i, word.active i
  frame : BigJoin ((v.pool.sansD16 v.root).part (E.part v.state))
    (v.pool.sansD16 v.root).slots (word.frame 0)

variable {v : Site E X}

/-- Test data on the *source* side. Every pass checks the selected
steps, both fits, the exact label and the freshness condition. -/
def Query.offered (w : Query v Z) (c : X → (thr A).Tr (Y ⊕ X)) (τ : X → Z) : Prop :=
  ∃ xs : ℕ → Core A (Y ⊕ Z),
    xs 0 = v.single (Tree.bind (Tree.rounds c w.rounds v.input) (Tree.rmap τ)) ∧
    ∀ i, w.word.active i → PoolScripts.Pass (model A).Mt (thr A).sem (xs i)
      (w.word.frame i) (w.word.line i) (xs (i+1)) (w.word.frame (i+1))

/-- A coherent play of the *open target batch*. The body square
supplies one. A completed finite test fixes the last cursor. -/
structure Reply (w : Query v Z) (d : Z → (thr A).Tr (Y ⊕ Z)) (τ : X → Z) where
  cores : ℕ → Core A (Y ⊕ Z)
  perms : ℕ → FinPerm A
  initial : cores 0 = v.single (Tree.rounds d w.rounds (τ v.input))
  play : PoolScripts.Play (model A).Mt (thr A).sem w.word v.names
    (fun π => ∀ i ∈ v.names, π i = i) cores perms
  final : ∀ n, (∀ i, w.word.active i ↔ i < n) →
    perms n • w.word.atPos v.names n = w.word.atPos v.names n

variable {w : Query v Z}

/-- Replay the side of a test up to a cut, or forever. Siblings
can step and the observer can move. Outside marks are those of E.
No feedback continuation can execute inside the reading. -/
structure Reading (w : Query v Z) (live : ℕ → Prop) (side : ℕ → Peers E) : Prop where
  initial : side 0 = (v.pool.sansD16 v.root, w.word.frame 0, v.state)
  active : ∀ i, live i → w.word.active i
  frame : ∀ i, live i → (side (i+1)).2.1 = w.word.frame (i+1)
  next : ∀ i, live i →
    let l := w.word.line i
    (E.resume (model A).Mt (thr A).sem (Tree.go (fun _ : Z => ⊥)) fun _ => False).move
      (side i) l.made l.learnt l.label (l.outside.getD false) (side (i+1))
  noFeedback : ∀ i, live i → ∀ t z p o, (w.word.line i).label ≠ .cont t (.inr z) p o

/-- A static reconstruction of the pool just before the root result
is collected. Undo that collection, undo each pending return, bind
the selected trees, and reunite them with the other threads. -/
def Reply.landing (a : Reply w d τ) (k : ℕ) (side : Peers E) (z : Z) (p : Owned A)
    (o : Option (thr A).Fml) (σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y) : Prop :=
  ∃ before pending selected,
    before.out.val v.root = some (.inr z, p) ∧ before.tok.val v.root = o ∧
    (before.dropOut v.root).dropTok v.root = (a.cores (k+1)).2 ∧
    Unret before.out.dom before pending ∧ PRel (Cont (Tree.go d)) NoRes pending selected ∧
    Split σ selected side.1

/-- The last line collects a projected result. It is evidence of a
return, never an external mark. Only the earlier lines need backing. -/
structure Cut (a : Reply w d τ) where
  pos : ℕ
  side : ℕ → Peers E
  reading : Reading w (· < pos) side
  live : w.word.active pos
  image : Z
  part : Owned A
  token : Option (thr A).Fml
  result : ((w.word.line pos).rename (a.perms (pos+1))).label = .cont v.root (.inr image) part token

variable {a : Reply w d τ}

noncomputable def Cut.peers (k : Cut a) : Peers E := a.perms k.pos • k.side k.pos

def Cut.marked (k : Cut a) : Prop := ∃ i < k.pos, (w.word.line i).outside = some true

/-- Check the next invariant on the reassembled resources and
threads. The source input may contain additional private names. -/
def Cut.continues (k : Cut a) (J : Set (X × Owned A)) (P : Site E X → Prop) : Prop :=
  ∀ σ, a.landing k.pos k.peers k.image k.part k.token σ →
    ∃ U x, v.names ∪ (a.cores (k.pos+1)).1 ∪ supp x ⊆ U ∧
      τ x = k.image ∧ (x, k.part) ∈ J ∧ P ⟨U, σ, k.peers.2.2, v.root, x, k.part⟩

/-- A finite path containing an actual marked move. -/
def ThroughMark {U : Type} (S : Sys U) (s t : U) : Prop :=
  ∃ u v, S.Reach s u ∧ S.move u true v ∧ S.Reach v t

/-- Either the side of the script continues with infinitely many
original marks, or a backed cut discharges the marks due up to
the next position of the plan. -/
def Reply.advances (a : Reply w d τ) (J : Set (X × Owned A)) (due : ℕ → Prop)
    (P : ℕ → Site E X → Prop) (i : ℕ) : Prop :=
  (∃ side, Reading w (fun _ => True) side ∧ w.word.marked) ∨
  ∃ (k : Cut a) (j : ℕ), i < j ∧ (∀ m, i ≤ m → m < j → due m → k.marked) ∧ k.continues J (P j)

/-- Positions can count rounds, batches or events of a source
schedule. Crossing a scheduled mark requires an actual outside
mark. Unmarked cuts may stutter in the whole pool. -/
structure Plan (sc : Finset A) (J : Set (X × Owned A))
    (c : X → (thr A).Tr (Y ⊕ X)) (d : Z → (thr A).Tr (Y ⊕ Z)) (τ : X → Z)
    (due : ℕ → Prop) (P : ℕ → Site E X → Prop) : Prop where
  often : ∀ i, ∃ j ≥ i, due j
  test : ∀ i v, P i v → Entry sc J d τ v → ∃ w : Query v Z, w.offered c τ ∧
    ∀ a : Reply w d τ, a.advances J due P i

/-- Extraction obligation for a single initial input and part. The
quantification is the original infinite-test clause of the order.
The plans inspect scripts of open batches, never a target run. -/
def PlansAt (J : Set (X × Owned A)) (sc D : Finset A)
    (c : X → (thr A).Tr (Y ⊕ X)) (d : Z → (thr A).Tr (Y ⊕ Z)) (τ : X → Z)
    (x : X) (p : Owned A) : Prop :=
  ∀ (E : Pool.Env A (Heap A) (thr A).Fml Y) [MulAction (FinPerm A) E.Q]
    U q t L o, D ⊆ U → Start E U L t p o q → Fits (thr A).sem (Cfg.one L t (Tree.dagger c x) p o) (E.part q) →
    Infs (model A).Mt (thr A).sem E U (Cfg.one L t (Tree.dagger c x) p o) q →
      ∃ due P, Plan (E := E) sc J c d τ due P ∧ P 0 ⟨U, Cfg.one L t (Tree.dagger d (τ x)) p o, q, t, x, p⟩

/-- The information in a return and a backed observer state. No
private thread, table entry or unprojected input is tested. -/
def Site.observed (F : ℕ → E.Q → Z → Owned A → Prop) (τ : X → Z) (i : ℕ) (v : Site E X) : Prop :=
  F i v.state (τ v.input) v.part

/-- Finite renewal by source offers alone. The test can depend on
all peers currently present. It has to work in any fitting pool at
this phase. Only lines before the feedback need backing. -/
structure Renewal (J : Set (X × Owned A)) (sc : Finset A) (c : X → (thr A).Tr (Y ⊕ X))
    (τ : X → Z) (due : ℕ → Prop) (F : ℕ → E.Q → Z → Owned A → Prop) : Prop where
  often : ∀ i, ∃ j ≥ i, due j
  test : ∀ (i : ℕ) (v : Site E X), sc ⊆ v.names → supp v.input ⊆ v.names → (v.input, v.part) ∈ J →
    (∃ u, v.pool.pool.val v.root = some (u, v.part)) → Known E v.names v.pool v.state →
    Fits (thr A).sem v.pool (E.part v.state) → Site.observed F τ i v →
    ∃ (w : Query v Z) (n k : ℕ) (side : ℕ → Peers E) (z : Z) (p : Owned A) (o : Option (thr A).Fml),
      w.offered c τ ∧ (∀ j, w.word.active j ↔ j < n) ∧ k < n ∧
      Reading w (· < k) side ∧
      (w.word.line k).label = .cont v.root (.inr z) p o ∧
      (due i → ∃ j < k, (w.word.line j).outside = some true) ∧ F (i+1) (side k).2.2 z p

/-- A test on one isolated thread. In any table and frame, its
steps can change the scheduler reservation but leave the pool intact. -/
def Stutters (u : (thr A).Tr Y) (t : A) (p : Owned A) (o : Option (thr A).Fml) : Prop :=
  ∀ T g i B N σ, Step (model A).Mt (thr A).sem (Cfg.one T t u p o) g i B N σ → σ = Cfg.one T t u p o

end SSA.Designated.SC.Std.ScriptLimit
