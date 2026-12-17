module

public import Silmaril.SSA.Refinement.UniformSwap.Entry.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Feedback

/-!
# Forward feedback and one-name tests

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- The forward order follows from a one-way square if no source
private atom can be isolated. No termination or name bound is needed. -/
theorem Square.forward (H : Square M sem J J' sd c c' τ) (h : NoIsolation M sem J sd c τ)
    {x : A} {p : Part 𝔸 W Fml} {D : Finset 𝔸} (hx : (x, p) ∈ J) (hd : sd ∪ supp x ∪ supp p ⊆ D) :
    LeRev M sem D (Tree.dagger c x) (Tree.dagger c' (τ x)) p :=
  Proofs.forward H h hx hd

/-- An equation with any such projected loop implies the one-name tests
against all named observers, with their contexts held fixed. -/
theorem Square.swaps_of_equiv (H : Square M sem J J' sd c c' τ)
    (eq : ∀ x p, (x, p) ∈ J → ∀ D : Finset 𝔸, sd ∪ supp x ∪ supp p ⊆ D →
      EquivRev M sem D (Tree.dagger c x) (Tree.dagger c' (τ x)) p) : Swaps M sem J sd c τ :=
  Proofs.swaps_of_equiv H eq

end SSA.Pool.UniformSwap
