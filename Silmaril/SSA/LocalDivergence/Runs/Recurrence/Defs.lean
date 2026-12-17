module

public import Silmaril.SSA.LocalDivergence.Runs.Defs
public import Silmaril.SSA.Refinement.RunUniformity.Escape.Thms
public import Silmaril.SSA.Refinement.RunUniformity.Traces.Thms

/-!
# Recurrence of pools at a fixed observer

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.RunLimit

open Nom PoolTraces SepAlg Sys.MarkBudget
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F Y : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A Y]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {D : Finset A} {σ ρ : Cfg A S W F Y} {q : E.Q}

/-- Some pool orbit recurs arbitrarily late on each reachable
internal-only infinite path. The reservation need never repeat.
The permutation acts on the *whole* configuration, children included. -/
def Recurrent (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Env A W F Y)
    (D : Finset A) (σ : Cfg A S W F Y) (q : E.Q) : Prop :=
  ∀ (z : E.Q) (K : ℕ → Finset A) (x : ℕ → Cfg A S W F Y),
    (sys M sem E).Reach (D, σ, q) (K 0, x 0, z) →
    (∀ i, (sys M sem E).step (K i, x i, z) (K (i + 1), x (i + 1), z)) →
    ∃ i, ∀ m, ∃ j ≥ m, ∃ π : FinPerm A, π • x j = x i

/-- Only the internal closure of each reachable position has to
be orbit finite. Different positions may require different finite sets. -/
def FiniteInternal (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Env A W F Y)
    (D : Finset A) (σ : Cfg A S W F Y) (q : E.Q) : Prop :=
  ∀ U ρ z, (sys M sem E).Reach (D, σ, q) (U, ρ, z) →
    ∃ F₀ : Finset (Cfg A S W F Y), ∀ V η,
      (sys M sem E).SReach (U, ρ, z) (V, η, z) → ∃ π : FinPerm A, π • η ∈ F₀

/-- Recurrence of the thread and its descendants at each start of
the open order. Peers included in the observer are unrestricted. -/
def RecurrentAt (M : Machine A S W) (sem : F → Set (Part A W F)) (D : Finset A)
    (u : Tree (thrSigF A F S).R Y) (p : Part A W F) : Prop :=
  ∀ (E : Env A W F Y) [MulAction (FinPerm A) E.Q] (V : Finset A) (q : E.Q)
    (t : A) (L : Tbl A W F) (o : Option F), D ⊆ V → Start E V L t p o q →
    Fits sem (Cfg.one L t u p o) (E.part q) → Recurrent M sem E V (Cfg.one L t u p o) q

/-- One named schedule and one actual internal path at a fixed
position of that schedule. At every vertex arbitrarily large
demands are possible. No pool orbit recurs infinitely often. -/
structure EscapeAt (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Env A W F Y)
    [MulAction (FinPerm A) E.Q] (D : Finset A) (σ : Cfg A S W F Y) (q : E.Q)
    (w : List (Letter E)) (more : Tail E) (v : Cursor E)
    (K : ℕ → Finset A) (x : ℕ → Cfg A S W F Y) : Prop where
  test : Escape (sys M sem (along D more)) (D, σ, ⟨q, w, 0⟩) (fun i => (K i, x i, v))
  reach : (sys M sem E).Reach (D, σ, q) (K 0, x 0, v.state)
  step : ∀ i, (sys M sem E).step (K i, x i, v.state) (K (i + 1), x (i + 1), v.state)
  separate : ∀ i j, i < j → ∀ π : FinPerm A,
    (∀ a ∈ D, π a = a) → π • v.state = v.state → π • x j ≠ x i
  leaves : ∀ i, ∃ m, ∀ j ≥ m, ∀ π : FinPerm A, π • x j ≠ x i

end SSA.Pool.RunLimit
