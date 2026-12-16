module

public import Silmaril.SSA.SafeTransfer.Defs
import Silmaril.Proofs.SSA.SafeTransfer.Total
import Silmaril.Proofs.SSA.SafeTransfer.Rename
import Silmaril.Proofs.SSA.SafeTransfer.Names

/-!
# Whole-tree transfer and chosen-formula safety

These laws extend Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md`,
K3f, h and i. See the [guide](README.md) for the necessary corrections.
-/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ} {X : Type u} [Nominal 𝔸 X]

section Total

variable {D : Finset 𝔸} {c : Tree S.R X} {h : W} {Q : Finset 𝔸 → Set (X × W)}
  {x : FramedConfig 𝔸 S W X}

/-- Equivalent test using accessibility and only reachable liveness obligations. -/
theorem framedProgress_iff :
    M.FramedProgress tot x ↔ Acc M.FramedNext x ∧
      ∀ y, Relation.ReflTransGen M.FramedNext y x → tot → M.FramedLive y :=
  SafeTransfer.progress_iff

/-- K3f for a whole tree, carrying arbitrary tokens, level and lockset. -/
theorem Safe.safeDTot (hs : M.Safe {emp} D c h Q) (hp : M.FramedProgress tot (D, c, h))
    (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeDTot tot sem lvl (framedPost Q τ O) Sp D (Tree.thrF c) (h, τ) m O :=
  SafeTransfer.toDetermined hp hs τ Sp m O

/-- The same transfer to the tree with no formula annotations. -/
theorem Safe.safeTot (hs : M.Safe {emp} D c h Q) (hp : M.FramedProgress tot (D, c, h))
    (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeTot tot sem lvl (framedPost Q τ O) Sp D (Tree.thr c) (h, τ) m O := by
  rw [← Tree.forget_thrF (Fml := Fml)]
  exact (hs.safeDTot hp τ Sp m O).safeTot

/-- Progress is necessary even if the embedding satisfies a much weaker postcondition. -/
theorem SafeTot.framedProgress {Qt : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeTot tot sem lvl Qt Sp D (Tree.thr c) p m O) :
    M.FramedProgress tot (D, c, p.1) :=
  SafeTransfer.ofChosen hs

/-- Given base safety, the extra condition for total transfer is exact. -/
theorem Safe.safeTot_iff (hs : M.Safe {emp} D c h Q)
    (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeTot tot sem lvl (framedPost Q τ O) Sp D (Tree.thr c) (h, τ) m O ↔
      M.FramedProgress tot (D, c, h) :=
  ⟨fun ht => ht.framedProgress, fun hp => hs.safeTot hp τ Sp m O⟩

end Total

variable {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml}
  {D : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml}
  {m : WithTop ℕ} {O : Finset ℕ}

/-- Equivariance of chosen-formula safety, with one-way postcondition transport. -/
theorem SafeT.smul
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) φ, lvl (π • φ) = lvl φ)
    (π : FinPerm 𝔸) (hQ : MovesPost π Q Q') (hSp : MovesPost π Sp Sp')
    (hs : M.SafeT tot sem lvl Q Sp D c p m O) :
    M.SafeT tot sem lvl Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O :=
  SafeTransfer.smulT hE hsem π (hlvl π) hQ hSp hs

/-- Renaming preserves the ordinal stage, including on both branches of a fork. -/
theorem SafeTO.smul {α : Ordinal.{u}}
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) φ, lvl (π • φ) = lvl φ)
    (π : FinPerm 𝔸) (hQ : MovesPost π Q Q') (hSp : MovesPost π Sp Sp')
    (hs : M.SafeTO tot sem lvl α Q Sp D c p m O) :
    M.SafeTO tot sem lvl α Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O :=
  SafeTransfer.smulTO hE hsem π (hlvl π) hQ hSp hs

/-- Equivariance of the least safety relation. -/
theorem SafeTot.smul
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) φ, lvl (π • φ) = lvl φ)
    (π : FinPerm 𝔸) (hQ : MovesPost π Q Q') (hSp : MovesPost π Sp Sp')
    (hs : M.SafeTot tot sem lvl Q Sp D c p m O) :
    M.SafeTot tot sem lvl Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) m O :=
  ⟨hs.choose, hs.choose_spec.smul hE hsem hlvl π hQ hSp⟩

/-- Exact equivariance. Only the levels at corresponding formulas must agree. -/
theorem SafeT.smul_iff {lvl' : Fml → ℕ}
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hlvl : ∀ φ, lvl' (π • φ) = lvl φ) :
    M.SafeT tot sem lvl' (permutePost π Q) (permutePost π Sp)
      (D.map π.toEmbedding) (π • c) (π • p) m O ↔ M.SafeT tot sem lvl Q Sp D c p m O :=
  SafeTransfer.iffT hE hsem π hlvl

/-- Exact equivariance at the same ordinal, allowing the level function to move. -/
theorem SafeTO.smul_iff {α : Ordinal.{u}} {lvl' : Fml → ℕ}
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hlvl : ∀ φ, lvl' (π • φ) = lvl φ) :
    M.SafeTO tot sem lvl' α (permutePost π Q) (permutePost π Sp)
      (D.map π.toEmbedding) (π • c) (π • p) m O ↔ M.SafeTO tot sem lvl α Q Sp D c p m O :=
  SafeTransfer.iffTO hE hsem π hlvl

/-- Exact equivariance of total safety. One may take `lvl' φ = lvl (π⁻¹ • φ)`. -/
theorem SafeTot.smul_iff {lvl' : Fml → ℕ}
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hlvl : ∀ φ, lvl' (π • φ) = lvl φ) :
    M.SafeTot tot sem lvl' (permutePost π Q) (permutePost π Sp)
      (D.map π.toEmbedding) (π • c) (π • p) m O ↔ M.SafeTot tot sem lvl Q Sp D c p m O :=
  exists_congr fun _ => SafeTO.smul_iff hE hsem π hlvl

/-- Part names stay known at both exits, even with name-dependent posts. Only (W1) is needed. -/
theorem SafeT.names (hW1 : NomSepAlg.W1 𝔸 W)
    (hp : supp p ⊆ D) (hs : M.SafeT tot sem lvl Q Sp D c p m O) :
    M.SafeT tot sem lvl (fun O E => {y | y ∈ Q O E ∧ supp y.2 ⊆ E})
      (fun O E => {q | q ∈ Sp O E ∧ supp q ⊆ E}) D c p m O :=
  SafeTransfer.namesT hW1 hp hs

/-- Knowing part names at exits costs no ordinal stages. -/
theorem SafeTO.names {α : Ordinal.{u}} (hW1 : NomSepAlg.W1 𝔸 W)
    (hp : supp p ⊆ D) (hs : M.SafeTO tot sem lvl α Q Sp D c p m O) :
    M.SafeTO tot sem lvl α (fun O E => {y | y ∈ Q O E ∧ supp y.2 ⊆ E})
      (fun O E => {q | q ∈ Sp O E ∧ supp q ⊆ E}) D c p m O :=
  SafeTransfer.namesTO hW1 hp hs

/-- Exit names for total safety without restricting formula choices. -/
theorem SafeTot.names (hW1 : NomSepAlg.W1 𝔸 W)
    (hp : supp p ⊆ D) (hs : M.SafeTot tot sem lvl Q Sp D c p m O) :
    M.SafeTot tot sem lvl (fun O E => {y | y ∈ Q O E ∧ supp y.2 ⊆ E})
      (fun O E => {q | q ∈ Sp O E ∧ supp q ⊆ E}) D c p m O :=
  ⟨hs.choose, hs.choose_spec.names hW1 hp⟩

/-- K3i with supported formula choices. Take E = D ∪ s for the original formulation. -/
theorem SafeT.forget_names
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) φ, lvl (π • φ) = lvl φ)
    (hW1 : NomSepAlg.W1 𝔸 W) (ha : Acts (SupportedChoice sem) c)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {E : Finset 𝔸} (hDE : D ⊆ E)
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeT tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) E c p m O) :
    M.SafeT tot sem lvl (namesPostT Q₀) (namesStopT S₀) D c p m O :=
  SafeTransfer.forgetT hE hsem hlvl hW1 ha hDE hQ hS hc hp hs

/-- Forgetting names preserves the ordinal bound. -/
theorem SafeTO.forget_names {α : Ordinal.{u}}
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) φ, lvl (π • φ) = lvl φ)
    (hW1 : NomSepAlg.W1 𝔸 W) (ha : Acts (SupportedChoice sem) c)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {E : Finset 𝔸} (hDE : D ⊆ E)
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeTO tot sem lvl α (fun O _ => Q₀ O) (fun O _ => S₀ O) E c p m O) :
    M.SafeTO tot sem lvl α (namesPostT Q₀) (namesStopT S₀) D c p m O :=
  SafeTransfer.forgetTO hE hsem hlvl hW1 ha hDE hQ hS hc hp hs

/-- The least relation with a smaller initial set and known part names at exits. -/
theorem SafeTot.forget_names
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) φ, lvl (π • φ) = lvl φ)
    (hW1 : NomSepAlg.W1 𝔸 W) (ha : Acts (SupportedChoice sem) c)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {E : Finset 𝔸} (hDE : D ⊆ E)
    (hQ : ∀ O, Supports (↑D : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D : Set 𝔸) (S₀ O))
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.SafeTot tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) E c p m O) :
    M.SafeTot tot sem lvl (namesPostT Q₀) (namesStopT S₀) D c p m O :=
  ⟨hs.choose, hs.choose_spec.forget_names hE hsem hlvl hW1 ha hDE hQ hS hc hp⟩

end SSA.Machine
