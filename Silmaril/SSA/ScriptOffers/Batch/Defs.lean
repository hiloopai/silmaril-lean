module

public import Silmaril.SSA.ScriptOffers.Project.Thms
public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Thms

/-!
# Testing batches of a source loop

Independent Silmaril development of Neel Krishnaswami's *ssa-v2*,
notes/concurrent/refinement.md §4.15 (T1–T5).
-/

@[expose] public section

namespace SSA.Designated.SC.Std.ScriptOffers

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

/-- Restore the source loop in exactly the target pool. In particular,
children, token, outbox, table and outside state are unchanged. -/
noncomputable def shadow (c : X → (thr A).Tr (Y ⊕ X)) (v : Site E X) : World E :=
  (v.names, v.pool.setThr v.root (Tree.dagger c v.input) v.part, v.state)

/-- The original continuation runs as a peer. Only the outside
environment can mark a move. -/
noncomputable abbrev observer (E : Pool.Env A (Heap A) (thr A).Fml Y)
    (c : X → (thr A).Tr (Y ⊕ X)) :=
  E.resume (model A).Mt (thr A).sem (Tree.go c) fun _ => False

/-- An actual open source run, indexed by every move of the observer.
The side pool may run the source continuation after collection. -/
structure Batch (v : Site E X) (c : X → (thr A).Tr (Y ⊕ X)) (n : ℕ) where
  word : PoolScripts.Script A (Heap A) (thr A).Fml (Y ⊕ X)
  xs : ℕ → Core A (Y ⊕ X)
  side : ℕ → Peers E
  run : Trace (model A).Mt (thr A).sem (observer E c) word xs side
  first : xs 0 = v.single (Tree.rounds c n v.input)
  initial : side 0 = (v.pool.sansD16 v.root, word.frame 0, v.state)
  frame : BigJoin ((v.pool.sansD16 v.root).part (E.part v.state))
    (v.pool.sansD16 v.root).slots (word.frame 0)

variable {v : Site E X} {n : ℕ}

def Batch.script (r : Batch v c n) (τ : X → Z) := project (Sum.map id τ) r.word

/-- A feedback collection, as distinct from an exit or a table move. -/
def Batch.feedback (r : Batch v c n) (i : ℕ) : Prop :=
  ∃ t x p o, (r.word.line i).label = .cont t (.inr x) p o

/-- Each feedback has a strictly earlier outside mark. -/
def Batch.delayed (r : Batch v c n) : Prop :=
  ∀ i, r.feedback i → ∃ j < i, (r.word.line j).outside = some true

/-- The continued source tree can be read using names the projected
tester has seen by this contact. The input itself may have more names. -/
def Batch.exposed (r : Batch v c n) (τ : X → Z) : Prop :=
  ∀ i t x p o, (r.word.line i).label = .cont t (.inr x) p o →
    Supports (↑((r.script τ).seen v.names (i+1)) : Set A) (Tree.dagger c x)

/-- Test the entire projected word, including the part after a cut. -/
noncomputable def Batch.query (r : Batch v c n) (vis : PoolScripts.Visible (r.script τ) v.names) : Query v Z :=
  ⟨n, r.script τ, vis, .inr r.run.live, r.frame⟩

end SSA.Designated.SC.Std.ScriptOffers
