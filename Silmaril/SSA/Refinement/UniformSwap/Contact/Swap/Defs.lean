module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Loop.Thms

/-!
# Changing a single dropped name at a fixed owned part

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

/-- Exchange an atom of the source input for one fresh for the input.
Both must be outside the parameters, the image and the owned part. -/
def PrivateSwap (sd : Finset 𝔸) (τ : A → A') (x : A) (p : Part 𝔸 W Fml) (i j : 𝔸) : Prop :=
  i ∈ privateNames sd τ x p ∧ j ∉ supp x ∪ (sd ∪ supp (τ x) ∪ supp p)

/-- Test the *same* source loop twice. The observer can mention both
atoms and is held fixed. The target body does not occur. -/
def SwapInvariant (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (J : Set (A × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Prop :=
  ∀ D x p i j, sd ∪ supp x ⊆ D → j ∈ D → (x, p) ∈ Machine.namesPost J D →
    PrivateSwap sd τ x p i j →
    EquivRet M sem D (Tree.dagger c x) (Tree.dagger c (FinPerm.swap i j • x)) p

end SSA.Pool.UniformSwap.Contact
