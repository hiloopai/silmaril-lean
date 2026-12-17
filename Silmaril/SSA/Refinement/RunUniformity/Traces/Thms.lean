module

public import Silmaril.SSA.Refinement.RunUniformity.Budget.Thms
public import Silmaril.SSA.LocalDivergence.Orbits.Thms
public import Silmaril.SSA.PoolTraces.Thms
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Traces

/-!
# Finite branching of named schedule tests

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.PoolTraces.MarkBudget

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A]

/-- Up to permutations fixing D, there are finitely many ways a
renaming can act on a finite support. The overlap with D matters. -/
theorem finite_renamings (D I : Finset A) :
    ∃ R : Finset (FinPerm A), ∀ π : FinPerm A, ∃ ρ ∈ R, ∃ ν : FinPerm A,
      (∀ a ∈ D, ν a = a) ∧ ∀ a ∈ I, (ν * π) a = ρ a :=
  Proofs.finite_renamings D I

variable [Infinite A] {S : ActSig.{u}} {W F X : Type u} [NomSepAlg A W] [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F X}
  [MulAction (FinPerm A) E.Q] {D G : Finset A} {σ : Cfg A S W F X} {q : E.Q}

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (f : F) (p : Part A W F), p ∈ sem f → π • p ∈ sem (π • f))
  (hf : LocalDivergence.FiniteBranching M sem X)

open Sys.MarkBudget (FiniteReps Bounded)

variable {more : Tail E} {v : Cursor E}

/-- Up to renaming outside the currently known set, the next letter has
finitely many labels, learned sets and cursor states. -/
theorem read_finite (hn : (along G more).Named D) (hv : Supports (↑D : Set A) v) :
    ∃ R : Finset (Finset A × MvLbl A W F X × Cursor E),
      ∀ B N l b u, Read G more v B N l b u →
        ∃ π : FinPerm A, (∀ x ∈ D, π x = x) ∧ (N.map π.toEmbedding, π • l, π • u) ∈ R :=
  Proofs.read_finite hn hv

include he hs in
/-- At a known cursor the immediate moves have finitely many
representatives for either mark, independently of pool safety. -/
theorem move_reps (k : Known (along G more) D σ v) (b : Bool) :
    let U := sys M sem (along G more)
    FiniteReps U (U.move (D, σ, v) b) :=
  Proofs.move_reps he hs k b

include he hs hf

/-- Finite successor classes for the whole pool and trace observer.
This does not require finite branching of the underlying environment. -/
theorem trace_reps (k : Known (along G more) D σ v) (g : Good M sem D σ (E.part v.state)) :
    let U := sys M sem (along G more)
    FiniteReps U (U.tr (D, σ, v)) ∧ FiniteReps U (U.move (D, σ, v) true) :=
  Proofs.trace_reps he hs hf k g

/-- Uniform bounds on finite marked prefixes are necessary and sufficient
for one infinitely marked run of this named schedule. -/
theorem trace_iff (hw : NomSepAlg.W1 A W) (k : Known (along G more) D σ v)
    (g : Good M sem D σ (E.part v.state)) :
    Infs M sem (along G more) D σ v ↔ Bounded (sys M sem (along G more)) (D, σ, v) :=
  Proofs.trace_iff he hs hf hw k g

end SSA.Pool.PoolTraces.MarkBudget
