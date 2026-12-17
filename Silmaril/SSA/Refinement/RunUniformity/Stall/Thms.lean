module

public import Silmaril.SSA.Refinement.RunUniformity.Traces.Thms
public import Silmaril.SSA.PoolTraces.History.Thms
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Stall

/-!
# A reachable stall in any failing named schedule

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

variable [Infinite A] {S : ActSig.{u}} {W F X : Type u} [NomSepAlg A W] [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F X}
  [MulAction (FinPerm A) E.Q] {D G : Finset A} {σ : Cfg A S W F X} {q : E.Q}

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (f : F) (p : Part A W F), p ∈ sem f → π • p ∈ sem (π • f))
  (hf : LocalDivergence.FiniteBranching M sem X)

open Sys.MarkBudget (FiniteReps Bounded)

open Sys.MarkBudget (Can Many Stall)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- Exact word coverage preserves a finite mark count even when the
source itself has no infinitely marked run. -/
theorem can_of_histories {ρ : Cfg A S W F X} (h : History.FiniteInclusion M sem E D σ ρ q)
    {n : ℕ} (yes : Can (sys M sem E) n (D, σ, q)) : Can (sys M sem E) n (D, ρ, q) :=
  Proofs.can_of_histories h yes

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- Finite word transfer preserves each finite demand for marks. -/
theorem many_of_histories {ρ : Cfg A S W F X} (h : History.FiniteInclusion M sem E D σ ρ q)
    (yes : Infs M sem E D σ q) : Many (sys M sem E) (D, ρ, q) :=
  Proofs.many_of_histories h yes

include he hs hf in
/-- A failing schedule has a linked infinite path of internal steps
that keeps every finite demand viable, but cannot make a mark
without losing that property. -/
theorem trace_stall {more : Tail E} {u : Cursor E} (hw : NomSepAlg.W1 A W)
    (k : Known (along G more) D σ u) (g : Good M sem D σ (E.part u.state))
    (ok : Many (sys M sem (along G more)) (D, σ, u))
    (no : ¬ Infs M sem (along G more) D σ u) :
    Stall (sys M sem (along G more)) (D, σ, u) :=
  Proofs.trace_stall he hs hf hw k g ok no

end SSA.Pool.PoolTraces.MarkBudget
