module

public import Silmaril.SSA.Refinement.NoFault.Domain.Thms
public import Silmaril.SSA.Refinement.LocalOutcomes.Thms

/-!
# The no-fault domain of the open-pool order

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §4.11 and
`notes/concurrent/invariant-safety.md` §§1.1, 3.1–3.3,
revision `a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
These independent definitions use the local fault of `Pool.LocalOutcomes`.
-/

@[expose] public section

namespace SSA.Refinement.NoFault

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- No reachable state beside this environment, including the start,
has a thread with a local fault. Fit and name support are separate. -/
def Free (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (u : Finset A × Cfg A S W F X × E.Q) : Prop :=
  ∀ v, (sys M sem E).Reach u v → ¬ LocalOutcomes.LocalFault M sem v.1 v.2.1

/-- (R-f) with the required support, for exactly the starts of `ShowsLeS`.
No result or stop-event postcondition is imposed. `Sp` selects permissible starts. -/
structure Domain (M : Machine A S W) (sem : F → Set (Part A W F))
    (Sp : Finset A → Set (Part A W F)) (s : Finset A)
    (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop where
  supports : Supports (↑s : Set A) c
  free : ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o,
    s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    Free M sem E (D, Cfg.one T t c p o, q)

/-- Both trees obey (R-f), with four observations and an arbitrary family of tests. -/
abbrev Order (M : Machine A S W) (sem : F → Set (Part A W F)) (tests : Set (Test A S W F X))
    (Sp : Finset A → Set (Part A W F)) (s : Finset A)
    (c d : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  On M sem tests {a | Domain M sem Sp s a p} Sp s c d p

/-- The five-clause proposal of §4.11. -/
abbrev LeS (M : Machine A S W) (sem : F → Set (Part A W F)) (Sp : Finset A → Set (Part A W F))
    (s : Finset A) (c d : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  Order M sem {dead} Sp s c d p

/-- Equality in the proposed domain. -/
def EquivS (M : Machine A S W) (sem : F → Set (Part A W F)) (Sp : Finset A → Set (Part A W F))
    (s : Finset A) (c d : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  LeS M sem Sp s c d p ∧ LeS M sem Sp s d c p

end SSA.Refinement.NoFault
