module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.SafeDNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section Supp

variable {𝔸 : Type*} {α : Type*} [MulAction (FinPerm 𝔸) α]

/-- A support of `x`, permuted, supports `π • x`. -/
theorem supports_map_smul (π : FinPerm 𝔸) {D : Finset 𝔸} {x : α}
    (h : Supports (↑D : Set 𝔸) x) : Supports (↑(D.map π.toEmbedding) : Set 𝔸) (π • x) :=
  proof_supports_map_smul π h

end Supp

namespace Tree

variable {𝔸 : Type u} {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

/-- A permutation of a node. -/
theorem smul_node_mk (π : FinPerm 𝔸) (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree S.R X) :
    π • node (R := S.R) ⟨k, v⟩ κ = node (R := S.R) ⟨k, π • v⟩ fun r => π • κ (π⁻¹ • r) :=
  proof_smul_node_mk π k v κ

/-- The inverse of a permutation, of a node. -/
theorem smul_inv_node_mk (π : FinPerm 𝔸) (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree S.R X) :
    π⁻¹ • node (R := S.R) ⟨k, v⟩ κ = node (R := S.R) ⟨k, π⁻¹ • v⟩ fun r => π⁻¹ • κ (π • r) :=
  proof_smul_inv_node_mk π k v κ

/-- A permutation that fixes a support of a node commutes with its subtrees. -/
theorem smul_sub_of_supports {s : Set 𝔸} {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree S.R X}
    (h : Supports s (node (R := S.R) ⟨k, v⟩ κ)) {σ : FinPerm 𝔸} (hσ : ∀ a ∈ s, σ a = a)
    (r : S.Ret k) : σ • κ r = κ (σ • r) :=
  proof_smul_sub_of_supports h hσ r

/-- A support of a node and of one of its results supports the subtree there. -/
theorem supports_sub_of_supports {D D₁ : Finset 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : S.Ret k → Tree S.R X} (h : Supports (↑D : Set 𝔸) (node (R := S.R) ⟨k, v⟩ κ))
    (hD : D ⊆ D₁) {r : S.Ret k} (hr : Supports (↑D₁ : Set 𝔸) r) :
    Supports (↑D₁ : Set 𝔸) (κ r) :=
  proof_supports_sub_of_supports h hD hr

end Tree

section Precise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

/-- A precise formula, permuted, is precise. -/
theorem Precise.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {P : Fml} (h : Precise sem P) : Precise sem (π • P) :=
  Precise.proof_smul hsem π h

end Precise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

/-! ## The steps of an equivariant machine -/

/-- An action that does not fault does not fault after a permutation. -/
theorem step_smul_ne_none (hE : M.Equivariant) (π : FinPerm 𝔸) {k : S.Kind} {v : S.Arg k}
    {w : W} (h : M.step ⟨k, v⟩ w ≠ none) : M.step ⟨k, π • v⟩ (π • w) ≠ none :=
  proof_step_smul_ne_none hE π h

/-- A step of an action, permuted. -/
theorem ActStep.smul (hE : M.Equivariant) (π : FinPerm 𝔸) {k : S.Kind} {v : S.Arg k} {w : W}
    {B : Finset 𝔸} {b : S.Ret k} {w' : W} (h : M.ActStep ⟨k, v⟩ w B b w') :
    M.ActStep ⟨k, π • v⟩ (π • w) (B.map π.toEmbedding) (π • b) (π • w') :=
  ActStep.proof_smul hE π h

/-! ## Equivariance of safety -/

section Smul

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}

/-- Safety along equations. -/
theorem SafeD.cast (hs : M.SafeD sem Q Sp D c p) (hD : D = D') (hc : c = c') (hp : p = p') :
    M.SafeD sem Q Sp D' c' p' :=
  SafeD.proof_cast hs hD hc hp

/-- Safety is equivariant.  The postconditions of the permuted thread have the permuted parts of the
postconditions. -/
theorem SafeD.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : M.SafeD sem Q Sp D c p) :
    M.SafeD sem Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) :=
  SafeD.proof_smul hE hsem π hQ hSp hs

/-- Safety is equivariant, with the image of the postconditions. -/
theorem SafeD.smul_image (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hs : M.SafeD sem Q Sp D c p) :
    M.SafeD sem (fun D' => π • Q (D'.map π⁻¹.toEmbedding))
      (fun D' => π • Sp (D'.map π⁻¹.toEmbedding)) (D.map π.toEmbedding) (π • c) (π • p) :=
  SafeD.proof_smul_image hE hsem π hs

end Smul

/-- Names that are not names of the tree or of the part can be forgotten, and at the end the names
of the part are known. -/
theorem SafeD.forget_names (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p) :
    M.SafeD sem (namesPost Q₀) (namesStop S₀) D c p :=
  SafeD.proof_forget_names hE hW1 hsem hQ hS hc hp hs

/-- The instance with nothing forgotten. -/
theorem SafeD.names (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D c p) :
    M.SafeD sem (namesPost Q₀) (namesStop S₀) D c p :=
  SafeD.forget_names hE hW1 hsem (s := ∅) hQ hS hc hp
    (hs.cast (Finset.union_empty D).symm rfl rfl)

end Machine

end SSA
