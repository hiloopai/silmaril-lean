module

public import Silmaril.SSA.Refinement.UniformSwap.Entry.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Entry

/-!
# Finite fresh reserves from transpositions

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

/-- A private swap preserves the invariant and projected input at the same part. -/
theorem Square.swap_entry (H : Square M sem J J' sd c c' τ) {x : A} {p : Part 𝔸 W Fml}
    (hx : (x, p) ∈ J) {D : Finset 𝔸} (hd : sd ∪ supp x ∪ supp p ⊆ D) {a b : 𝔸}
    (ha : a ∉ sd ∪ supp (τ x) ∪ supp p) (hb : b ∉ D) :
    let y := FinPerm.swap a b • x
    (y, p) ∈ J ∧ τ y = τ x ∧ supp y ⊆ insert b ((supp x).erase a) :=
  Proofs.swap_entry H hx hd ha hb

/-- One-name tests suffice for a finite, cut-specific reserve. -/
theorem Square.freshens (H : Square M sem J J' sd c c' τ) (step : Swaps M sem J sd c τ) :
    Freshens M sem J sd c τ := Proofs.freshens H step

end SSA.Pool.UniformSwap
