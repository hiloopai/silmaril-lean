module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUntil.Thms

/-!
# Tests of reachable open pools

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §§4.1, 4.2, 4.5(ii),
revision `a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
This independent extension parameterizes the extra observations and retains the
public four-clause order with `SafeDRev` on both trees.
-/

@[expose] public section

namespace SSA.Refinement.Observations

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- Neither a pool step nor an environment move (marked or unmarked) is possible. -/
def Disabled {U : Type*} (L : Sys U) (u : U) : Prop := ∀ v, ¬ L.tr u v

/-- A predicate of the configuration and the proposition that the joint system is disabled. -/
abbrev Test (A : Type u) (S : ActSig.{u}) (W F X : Type u) :=
  Cfg A S W F X → Prop → Prop

/-- Observe only the environment endpoint of a finite run passing the test with
at least one live thread and no thread at bottom. The final known names are hidden. -/
def At (M : Machine A S W) (sem : F → Set (Part A W F)) (P : Test A S W F X)
    (E : Pool.Env A W F X) (D : Finset A) (σ : Cfg A S W F X) (q q' : E.Q) : Prop :=
  ∃ D' ρ, (sys M sem E).Reach (D, σ, q) (D', ρ, q') ∧ ρ.pool.dom ≠ ∅ ∧
    ¬ ρ.AtBot ∧ P ρ (Disabled (sys M sem E) (D', ρ, q'))

/-- All four old observations and every selected test at a fixed pool start. -/
structure PoolOrder (M : Machine A S W) (sem : F → Set (Part A W F))
    (tests : Set (Test A S W F X)) (E : Pool.Env A W F X) (D : Finset A)
    (σ τ : Cfg A S W F X) (q : E.Q) : Prop where
  base : PoolLe M sem E D σ τ q
  extra : ∀ P ∈ tests, ∀ q', At M sem P E D σ q q' → At M sem P E D τ q q'

/-- Add tests with exactly the starts, stop posts and names of `ShowsLeS`. -/
structure Order (M : Machine A S W) (sem : F → Set (Part A W F))
    (tests : Set (Test A S W F X)) (Sp : Finset A → Set (Part A W F)) (s : Finset A)
    (c c' : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop where
  base : LeSRev M sem Sp s c c' p
  extra : ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] (D : Finset A) (q : E.Q)
    (t : A) (T : Tbl A W F) (o : Option F), s ⊆ D → Start E D T t p o q →
    StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    ∀ P ∈ tests, ∀ q', At M sem P E D (Cfg.one T t c p o) q q' →
      At M sem P E D (Cfg.one T t c' p o) q q'

/-- With the sibling fixed, each whole-pool predicate has a test on the first pool.
The disabled flag describes the joint system in either reading. -/
def Factors (tests : Set (Test A S W F X)) : Prop :=
  ∀ P ∈ tests, ∀ sibling, ∃ R ∈ tests, ∀ σ ρ b, Split σ ρ sibling → (P σ b ↔ R ρ b)

/-- Detect every live dead state and reject an enabled singleton return. -/
structure Separates (tests : Set (Test A S W F X)) : Prop where
  detects : ∀ σ, σ.pool.dom ≠ ∅ → ¬ σ.AtBot → ∃ P ∈ tests, P σ True
  rejects : ∀ P ∈ tests, ∀ T t x p o, ¬ P (Cfg.one T t (Tree.ret x) p o) False

/-- The single test in §4.1. -/
def dead : Test A S W F X := fun _ disabled => disabled

/-- A larger family. At a dead state one may additionally test the shared table. -/
def byTable : Set (Test A S W F X) :=
  {P | ∃ H : Tbl A W F → Prop, P = fun σ disabled => disabled ∧ H σ.toTbl}

end SSA.Refinement.Observations
