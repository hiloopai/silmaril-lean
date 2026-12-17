module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Orbits
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Path

/-!
# Internal recurrence and one-run marked compactness

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom PoolTraces SepAlg Sys.MarkBudget
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F Y : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A Y]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {D : Finset A} {σ ρ : Cfg A S W F Y} {q : E.Q}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
  (hf : FiniteOutcomes M)

omit [Infinite A] in
/-- Any cofinally recurring supported orbit contains a cofinally
recurring orbit for the pointwise stabilizer of a chosen finite register. -/
theorem repeat_fixing {Z : Type*} [MulAction (FinPerm A) Z] (x : ℕ → Z) (i : ℕ)
    {I : Finset A} (hi : Supports (↑I : Set A) (x i)) (G : Finset A)
    (hits : ∀ m, ∃ j ≥ m, ∃ π : FinPerm A, π • x j = x i) :
    ∃ j, ∀ m, ∃ k ≥ m, ∃ π : FinPerm A, (∀ a ∈ G, π a = a) ∧ π • x k = x j :=
  Proofs.repeat_fixing x i hi G hits

omit [MulAction (FinPerm A) E.Q] in
/-- Local orbit finiteness suffices. No bound on all reachable pools is needed. -/
theorem FiniteInternal.recurrent (h : FiniteInternal M sem E D σ q) : Recurrent M sem E D σ q :=
  Proofs.finite_recurrent h

include hw he hs in
/-- A known pool and observer can be renamed jointly and given a
different reservation, preserving the exact delay of a finite demand. -/
theorem rename_delay {G V : Finset A} (named : E.Named G) (sub : G ⊆ D) (known : Known E D σ q)
    (π : FinPerm A) (fix : ∀ a ∈ G, π a = a) {n k : ℕ}
    (d : Delay (sys M sem E) n k (D, σ, q)) :
    Delay (sys M sem E) n k (V, π • σ, π • q) :=
  Proofs.rename_delay hw he hs named sub known π fix d

variable {w : List (Letter E)} {more : Tail E}

/-- An internal path that leaves every orbit refutes recurrence. -/
theorem EscapeAt.not_recurrent {v K x} (h : EscapeAt M sem E D σ q w more v K x) :
    ¬ Recurrent M sem E D σ q :=
  Proofs.not_recurrent h

include hw hp he hs hf in
/-- One fixed word with every finite demand but no infinite run
forces a single escaping path in the actual pool. -/
theorem trace_escape (k : Known E D σ q) (ok : Sound M sem E (D, σ, q))
    (many : Many (sys M sem (along D more)) (D, σ, ⟨q, w, 0⟩))
    (no : ¬ Infs M sem (along D more) D σ ⟨q, w, 0⟩) :
    ∃ v K x, EscapeAt M sem E D σ q w more v K x :=
  Proofs.trace_escape hw hp he hs hf k ok many no

include hw hp he hs hf in
/-- Coherent marked execution without a delay bound or a bound on
the size of successive observer positions. -/
theorem Recurrent.infs (h : Recurrent M sem E D σ q) (k : Known E D σ q)
    (ok : Sound M sem E (D, σ, q))
    (many : Many (sys M sem (along D more)) (D, σ, ⟨q, w, 0⟩)) :
    Infs M sem (along D more) D σ ⟨q, w, 0⟩ := by
  by_contra no
  obtain ⟨_, _, _, e⟩ := trace_escape hw hp he hs hf k ok many no
  exact e.not_recurrent h

end SSA.Pool.RunLimit
