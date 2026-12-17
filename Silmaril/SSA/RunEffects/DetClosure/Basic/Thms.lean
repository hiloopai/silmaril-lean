module

public import Silmaril.SSA.RunEffects.DetClosure.Defs
import Silmaril.Proofs.SSA.RunEffects.DetClosure.Basic

/-!
# Least lower closure, at any machine

Silmaril proofs of the closure and reservation laws in Neel Krishnaswami's
`notes/concurrent/invariant-safety.md` §7.13 (F).
-/

public section

namespace SSA.RunEffects.DetClosure

universe u

open Nom SepAlg
open scoped ProdAlg

variable {N W F : Type u} [DecidableEq N] [Infinite N] {S : ActSig.{u}}
  [NomSepAlg N W] [Nominal N F] [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]
  {M : Machine N S W} {sem : F → Set (Part N W F)}
  {X : Type u} [Nominal N X] {D K : Finset N}
  {c d : Tree (thrSigF N F S).R X} {p : Part N W F}

/-- Keep the finite enlargement inside the clause when the public reservation shrinks. -/
theorem DetR.restrict (dk : D ⊆ K) (h : DetR M sem K c p) : DetR M sem D c p :=
  Proofs.restrict dk h

/-- Increase reservations throughout the derivation. -/
theorem DetR.mono (h : DetR M sem D c p) (dk : D ⊆ K) : DetR M sem K c p :=
  Proofs.mono h dk

/-- The reservation can change in either direction. -/
theorem DetR.any (h : DetR M sem D c p) : DetR M sem K c p :=
  (h.mono (Finset.subset_union_left (s₂ := K))).restrict Finset.subset_union_right

/-- A refinement inherits the determinacy of its upper bound. -/
theorem DetR.of_le (le : Pool.LeRet M sem D c d p) (h : DetR M sem D d p) : DetR M sem D c p :=
  Proofs.of_le le h

/-- Use `closed.bind` or `closed.dagger` to compose valid trees without a determinacy law. -/
theorem closed : Closed M sem (DetR M sem) := Proofs.closed

/-- Induction into any family containing the witnesses and closed under the three rules. -/
theorem least {P : Predicate N W F S} (H : Closed M sem P) (h : DetR M sem D c p) : P D c p :=
  Proofs.least H h

/-- The closure coincides with the witness predicate whenever the latter satisfies the laws. -/
theorem iff_single_of_closed (H : Closed M sem (Pool.DetR M sem)) :
    DetR M sem D c p ↔ Pool.DetR M sem D c p :=
  ⟨least H, DetR.thr⟩

end SSA.RunEffects.DetClosure
