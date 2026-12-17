module

public import Silmaril.SSA.Refinement.UniformSwap.RankReverse.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankReverse

/-!
# Feedback tested in reverse

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {J₀ : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {x : A}
  (H : UnifHypRev M sem J₀ J' sd c c' τ) (test : RoundBack M sem J₀ sd c c' τ)
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

include H test

/-- In the reverse direction too, comparing the projected bodies gives all
mark demands on the loops. No inverse or name guard on the map is needed. -/
theorem ranked_loop_back (k : Test.{u}) (env : sd ∪ supp x ⊆ D) (mem : (x, p) ∈ J₀ D) :
    RankAt M sem k D (Tree.dagger c' (τ x)) (Tree.dagger c x) p :=
  (Sys.MarkRank.Proofs.within_self (Proofs.loop_back H test k) D (Finset.union_subset_iff.mp env).1
    (.inr x) p mem (by rw [supp_inr]; exact (Finset.union_subset_iff.mp env).2)).2

end SSA.Pool.UniformSwap
