module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.SafeDNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDNames.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

/-! ## Equivariance of safety -/

section Smul

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}

/-- Safety along equations. -/
theorem SafeDRev.cast (hs : M.SafeDRev sem Q Sp D c p) (hD : D = D') (hc : c = c') (hp : p = p') :
    M.SafeDRev sem Q Sp D' c' p' :=
  SafeDRev.proof_cast hs hD hc hp

/-- Safety is equivariant.  The postconditions of the permuted thread have the permuted parts of the
postconditions. -/
theorem SafeDRev.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : M.SafeDRev sem Q Sp D c p) :
    M.SafeDRev sem Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) :=
  SafeDRev.proof_smul hE hsem π hQ hSp hs

/-- Safety is equivariant, with the image of the postconditions. -/
theorem SafeDRev.smul_image (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hs : M.SafeDRev sem Q Sp D c p) :
    M.SafeDRev sem (fun D' => π • Q (D'.map π⁻¹.toEmbedding))
      (fun D' => π • Sp (D'.map π⁻¹.toEmbedding)) (D.map π.toEmbedding) (π • c) (π • p) :=
  SafeDRev.proof_smul_image hE hsem π hs

end Smul

/-- Names that are not names of the tree or of the part can be forgotten, and at the end the names
of the part are known. -/
theorem SafeDRev.forget_names (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p) :
    M.SafeDRev sem (namesPost Q₀) (namesStop S₀) D c p :=
  SafeDRev.proof_forget_names hE hW1 hsem hQ hS hc hp hs

/-- The instance with nothing forgotten. -/
theorem SafeDRev.names (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D c p) :
    M.SafeDRev sem (namesPost Q₀) (namesStop S₀) D c p :=
  SafeDRev.forget_names hE hW1 hsem (s := ∅) hQ hS hc hp
    (hs.cast (Finset.union_empty D).symm rfl rfl)

end Machine

end SSA
