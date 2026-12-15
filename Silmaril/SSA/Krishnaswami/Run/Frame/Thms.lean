module

public import Silmaril.SSA.Krishnaswami.Run.Frame.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Frame

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Frame.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

section Sets

variable {𝔸 : Type*} {α : Type*} [MulAction (FinPerm 𝔸) α]

/-- A set is supported by `s` if every permutation that fixes `s` maps it into itself. -/
theorem supports_set {s : Set 𝔸} {A : Set α}
    (h : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ p ∈ A, π • p ∈ A) : Supports s A :=
  proof_supports_set h

theorem _root_.SSA.Nom.Supports.smul_mem {s : Set 𝔸} {A : Set α} (h : Supports s A) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ s, π a = a) {p : α} (hp : p ∈ A) : π • p ∈ A :=
  _root_.SSA.Nom.Supports.proof_smul_mem h hπ hp

end Sets

namespace SepAlg

variable {W : Type*} [SepAlg W] {X : Type*}

/-- Associativity, from right to left. -/
theorem join_assoc' {h f g fg w : W} (h1 : Join h fg w) (h2 : Join f g fg) :
    ∃ hf, Join h f hf ∧ Join hf g w :=
  proof_join_assoc' h1 h2

end SepAlg

theorem supports_starPost {𝔸 : Type*} {W X : Type*} [NomSepAlg 𝔸 W] [MulAction (FinPerm 𝔸) X]
    {sQ sF : Set 𝔸} {Q : Set (X × W)} {F : Set W} (hQ : Supports sQ Q) (hF : Supports sF F) :
    Supports (sQ ∪ sF) (SepAlg.starPost Q F) :=
  proof_supports_starPost hQ hF

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

/-- 3.6 (c): the frame. -/
theorem Triple.frame {c : Tree S.R X} {P F : Set W} {Q : Set (X × W)} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F) (hT : M.Triple c P Q) :
    M.Triple c (SepAlg.star P F) (SepAlg.starPost Q F) :=
  Triple.proof_frame hQ hF hT

/-- 3.6 (c), total. -/
theorem TripleTotal.frame {c : Tree S.R X} {P F : Set W} {Q : Set (X × W)} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F) (hT : M.TripleTotal c P Q) :
    M.TripleTotal c (SepAlg.star P F) (SepAlg.starPost Q F) :=
  TripleTotal.proof_frame hQ hF hT

end Machine

end SSA
