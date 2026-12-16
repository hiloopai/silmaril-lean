module

public import Silmaril.SSA.PoolTraces.History.Thms

/-!
# Coherent marked paths in the released pool system

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Pool.PoolTraces.History

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {E : Env A W F X}

/-- Act on all the visible data of one event. The mark is unchanged. -/
def Event.rename [MulAction (FinPerm A) E.Q] (π : FinPerm A) (e : Event E) : Event E :=
  ⟨π • e.src, e.made.map π.toEmbedding, π • e.label, e.mark, π • e.dst⟩

/-- A checkpoint remembers the real pool and observer state, with the
chronological history since the start. -/
structure Checkpoint (S : ActSig.{u}) (E : Env A W F X) where
  state : Finset A × Cfg A S W F X × E.Q
  word : List (Event E)

variable (M : Machine A S W) (sem : F → Set (Part A W F))

/-- Advance along a finite word and then take a marked move. Earlier
moves in the segment may also be marked. -/
def Segment (s t : Checkpoint S E) : Prop :=
  ∃ w y, ∃ e : Event E, Along M sem E w s.state y ∧
    EMove sem E.part (fun q B N l q' =>
      E.move q B N l true q' ∧ e = ⟨q, B, l, true, q'⟩) y t.state ∧
    t.word = s.word ++ w ++ [e]

/-- A single path of linked segments with infinitely many marks. -/
def Marked (s : Finset A × Cfg A S W F X × E.Q) (r : ℕ → Checkpoint S E) : Prop :=
  r 0 = ⟨s, []⟩ ∧ ∀ n, Segment M sem (r n) (r (n + 1))

/-- Each target checkpoint matches a whole source prefix under one
permutation fixing the initial names. Strict increase makes the match
cofinal. Permutations can change between checkpoints. -/
def Matches [MulAction (FinPerm A) E.Q] (D : Finset A) (r r' : ℕ → Checkpoint S E) : Prop :=
  ∃ f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧ ∀ n, ∃ π : FinPerm A,
    (∀ a ∈ D, π a = a) ∧ (r' n).word = (r (f n)).word.map (Event.rename π)

/-- Lift each individual infinite path, preserving correlations of names
across its observer moves. The two pools need not take the same steps. -/
def MarkedInclusion (E : Env A W F X) [MulAction (FinPerm A) E.Q] (D : Finset A)
    (σ τ : Cfg A S W F X) (q : E.Q) : Prop :=
  ∀ r, Marked M sem (D, σ, q) r → ∃ r', Marked M sem (D, τ, q) r' ∧ Matches D r r'

/-- Exact finite histories, including divergence endpoints, and a coherent
infinite history up to nominal renaming. -/
structure Inclusion (E : Env A W F X) [MulAction (FinPerm A) E.Q] (D : Finset A)
    (σ τ : Cfg A S W F X) (q : E.Q) : Prop where
  finite : FiniteInclusion M sem E D σ τ q
  marked : MarkedInclusion M sem E D σ τ q

end SSA.Pool.PoolTraces.History
