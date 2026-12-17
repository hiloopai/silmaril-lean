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

end SSA.Designated.SC.Std.ScriptLimit
