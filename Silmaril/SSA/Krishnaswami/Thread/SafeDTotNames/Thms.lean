module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotNames.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.SafeDTotNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDTotNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section Held

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A part with no held cell, permuted, has no held cell. -/
theorem NoHeld.smul (π : FinPerm 𝔸) {p : Part 𝔸 W Fml} (h : NoHeld p) : NoHeld (π • p) :=
  NoHeld.proof_smul π h

end Held

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ} {X : Type u} [Nominal 𝔸 X]

/-- An action that has an outcome has one after a permutation. -/
theorem step_smul_ne_empty (hE : M.Equivariant) (π : FinPerm 𝔸) {k : S.Kind} {v : S.Arg k}
    {w : W} (h : M.step ⟨k, v⟩ w ≠ some ∅) : M.step ⟨k, π • v⟩ (π • w) ≠ some ∅ :=
  proof_step_smul_ne_empty hE π h

/-! ## Equivariance of safety -/

section Smul

variable {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D D' : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

/-- Safety with levels is equivariant, for a level that does not read names.  The postconditions of
the permuted thread have the permuted parts of the postconditions. -/
theorem SafeDTot.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ)
    (π : FinPerm 𝔸)
    (hQ : ∀ O D₁ y, y ∈ Q O D₁ → π • y ∈ Q' O (D₁.map π.toEmbedding))
    (hSp : ∀ O D₁ y, y ∈ Sp O D₁ → π • y ∈ Sp' O (D₁.map π.toEmbedding))
    (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) :
    M.SafeDTot tot sem lvl Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O :=
  SafeDTot.proof_smul hE hsem hlvl π hQ hSp hs

end Smul

/-- Names that are not names of the tree or of the part can be forgotten, and at the end the names
of the part are known. -/
theorem SafeDTot.forget_names (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {D s : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ}
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeDTot tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) (D ∪ s) c p m O) :
    M.SafeDTot tot sem lvl (namesPostT Q₀) (namesStopT S₀) D c p m O :=
  SafeDTot.proof_forget_names hE hW1 hsem hlvl hQ hS hc hp hs

/-- The instance with nothing forgotten. -/
theorem SafeDTot.names (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ}
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeDTot tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) D c p m O) :
    M.SafeDTot tot sem lvl (namesPostT Q₀) (namesStopT S₀) D c p m O :=
  SafeDTot.forget_names hE hW1 hsem hlvl (s := ∅) hQ hS hc hp
    (by simpa only [Finset.union_empty] using hs)

end Machine

end SSA
