module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Watch.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Reserve

/-!
# Marked runs after a private change of observer names

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q]

variable {D R : Finset A} {σ : Cfg A S W F X} {q : E.Q}
variable {u : State S E} {i : A} {I : Set A}

/-- Erasing from a known support detects every possible smaller
support, including for observers with no global nominal instance. -/
theorem supports_erase_iff {Z : Type u} [MulAction (FinPerm A) Z] {z : Z}
    (h : Supports (↑D : Set A) z) :
    Supports (↑(D.erase i) : Set A) z ↔ ∃ U : Finset A, i ∉ U ∧ Supports (↑U : Set A) z :=
  Proofs.supports_erase_iff h

/-- Neither side can have forgotten an atom that will be exposed. -/
theorem Exposed.retained (h : Exposed M sem E i u) : i ∈ retained u Set.univ := by
  cases h <;> assumption

/-- If every infinitely marked path is blocked, at least one
initially tracked name reaches an actual label or observer part. -/
theorem exposed_of_blocked (yes : (sys M sem E).Inf u) (no : ¬ (watch M sem E).Inf (u, I)) :
    ∃ i ∈ I, Exposed M sem E i u :=
  Proofs.exposed_of_blocked yes no

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include hw he hs in
/-- One surviving source run suffices, even if other runs expose the
names. Reserve finitely many probes and change just the observer. -/
theorem infs_reserved {G I : Finset A} (en : E.Named G) (k : Known E D σ q)
    (apart : Disjoint D R) (ps : List (FinPerm A))
    (swaps : ∀ π ∈ ps, ∃ i ∈ I, i ∈ D ∧ ∃ j ∈ R, π = FinPerm.swap i j)
    (comm : ∀ π ∈ ps, ∀ ρ ∈ ps, Commute π ρ) (fixed : ∀ π ∈ ps, ∀ i ∈ G, π i = i)
    (part : ∀ π ∈ ps, π • E.part q = E.part q)
    (yes : (watch M sem E).Inf ((D, σ, q), ↑I)) :
    Infs M sem E (D ∪ R) σ (ps.prod • q) :=
  Proofs.infs_reserved hw he hs en k apart ps swaps comm fixed part yes

end SSA.Pool.UniformSwap.Contact
