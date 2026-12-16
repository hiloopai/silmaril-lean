module

public import Silmaril.SSA.RetainedNames.Projection
import Silmaril.Proofs.SSA.RetainedNames.Pool

/-! # Safety and postconditions in the two-thread pool -/

@[expose] public section

namespace Silmaril.SSA.RetainedNames

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

variable {M : Machine 𝔸 S W} {L : Context 𝔸 El W} {X Y : Type u}
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
  {c₁ c₁' : Tree (knownSig 𝔸 S El W).R X} {c₂ c₂' : Tree (knownSig 𝔸 S El W).R Y}
  [DecidableEq ι] {D B : Finset 𝔸} {q g w w' : W × Free ι}

/-- Neel Krishnaswami’s §8.8 pool proposition. At every prefix with names apart,
neither head faults and both parts fit the shared invariant beside the original frame.
A returned thread already satisfies its postcondition, even while its peer runs. -/
theorem pool_reaches (hW : NomSepAlg.W1 𝔸 W) (hi : M.NoInvent)
    (a₁ : Acts (Allowed M L) c₁) (a₂ : Acts (Allowed M L) c₂)
    (t₁ : (M.withKnown El).Triple c₁ (kn P₁) (knPost Q₁))
    (t₂ : (M.withKnown El).Triple c₂ (kn P₂) (knPost Q₂))
    (known : Known D c₁ c₂ w) (hQ₁ : Supports (↑D : Set 𝔸) Q₁) (hQ₂ : Supports (↑D : Set 𝔸) Q₂)
    (init : q ∈ star (up ι (star P₁ P₂)) (LockInv (locks M L))) (frame : Join q g w)
    (run : (shared M L).PReaches D c₁ c₂ w c₁' c₂' w') :
    (∀ a κ, c₁' = Tree.node a κ → (shared M L).step a w' ≠ none) ∧
    (∀ a κ, c₂' = Tree.node a κ → (shared M L).step a w' ≠ none) ∧
    ∃ h₁ h₂ p s q', Join h₁ h₂ p ∧ s ∈ LockInv (locks M L) ∧
      Join (p, Free.none) s q' ∧ Join q' g w' ∧
      (∀ x, c₁' = Tree.ret x → (x, h₁) ∈ Q₁) ∧ (∀ y, c₂' = Tree.ret y → (y, h₂) ∈ Q₂) :=
  Proofs.pool_reaches hW hi a₁ a₂ t₁ t₂ known hQ₁ hQ₂ init frame run

/-- On an apart exit the actual returned values and heap satisfy the joint postcondition. -/
theorem pool_exits (hW : NomSepAlg.W1 𝔸 W) (hi : M.NoInvent)
    (a₁ : Acts (Allowed M L) c₁) (a₂ : Acts (Allowed M L) c₂)
    (t₁ : (M.withKnown El).Triple c₁ (kn P₁) (knPost Q₁))
    (t₂ : (M.withKnown El).Triple c₂ (kn P₂) (knPost Q₂))
    (known : Known D c₁ c₂ w) (hQ₁ : Supports (↑D : Set 𝔸) Q₁) (hQ₂ : Supports (↑D : Set 𝔸) Q₂)
    (init : q ∈ star (up ι (star P₁ P₂)) (LockInv (locks M L))) (frame : Join q g w)
    {x : X} {y : Y} (run : (shared M L).PExits D c₁ c₂ w B x y w') :
    ∃ q', Join q' g w' ∧ ((x, y), q') ∈
      starPost (upPost ι (parPost 𝔸 Q₁ Q₂)) (LockInv (locks M L)) :=
  Proofs.pool_exits hW hi a₁ a₂ t₁ t₂ known hQ₁ hQ₂ init frame run

end Silmaril.SSA.RetainedNames
