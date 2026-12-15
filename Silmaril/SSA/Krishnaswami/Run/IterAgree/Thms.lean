module

public import Silmaril.SSA.Krishnaswami.Run.Rounds.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Run.IterAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/IterAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Loops: agreement, and termination by a variant (lab-assertions-theory.md 3.8 (d), 3.9)

* `Triple.intro`, `Triple.conseq`: a triple from what its exits satisfy; consequence.
* `Agree.dagger`, 3.8 (d): if `c x : 𝓘_x ⟶ 𝒬 + 𝓘` and `c x ≈ c' x` on `𝓘_x` for every `x`, then
  `c† x ≈ c'† x` on `𝓘_x`.
* `TripleTotal.dagger`, 3.9: iteration with a variant.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

theorem sumPost_mono {X Y W : Type*} (Q : Set (Y × W)) {I I' : Set (X × W)} (h : I ⊆ I') :
    sumPost Q I ⊆ sumPost Q I' :=
  proof_sumPost_mono Q h

theorem supports_sumPost {𝔸 : Type*} {X Y W : Type*} [MulAction (FinPerm 𝔸) X]
    [MulAction (FinPerm 𝔸) Y] [MulAction (FinPerm 𝔸) W] {sQ sI : Finset 𝔸} [DecidableEq 𝔸]
    {Q : Set (Y × W)} {I : Set (X × W)} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hI : Supports (↑sI : Set 𝔸) I) : Supports (↑(sQ ∪ sI) : Set 𝔸) (sumPost Q I) :=
  proof_supports_sumPost hQ hI

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- A triple holds if no run faults and every exit whose names avoid the frame, the
postcondition and a set `D₀` is in the postcondition, with the frame untouched. -/
theorem Triple.intro (hE : M.Equivariant) {e : Tree S.R Z} {P : Set W}
    {Q : Set (Z × W)} {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) (D₀ : Finset 𝔸)
    (H : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ¬ M.Faults e w ∧
      ∀ B z w', M.Exits e w B z w' → Disjoint B (supp g ∪ sQ ∪ D₀) →
        ∃ h₁, SepAlg.Join h₁ g w' ∧ (z, h₁) ∈ Q) : M.Triple e P Q :=
  Triple.proof_intro hE hQ D₀ H

/-- Consequence. -/
theorem Triple.conseq (hE : M.Equivariant) {e : Tree S.R Z} {P P' : Set W}
    {Q Q' : Set (Z × W)} {sQ sQ' : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQ' : Supports (↑sQ' : Set 𝔸) Q') (hT : M.Triple e P Q) (hP : P' ⊆ P) (hQQ : Q ⊆ Q') :
    M.Triple e P' Q' :=
  Triple.proof_conseq hE hQ hQ' hT hP hQQ

/-- What agreement gives about a run that exits. -/
theorem Agree.exit (hE : M.Equivariant) {e e' : Tree S.R Z} {P : Set W}
    (hA : M.Agree e e' P) {h g w : W} (hh : h ∈ P) (hj : SepAlg.Join h g w)
    (hnf : ¬ M.Faults e w) {B : Finset 𝔸} {z : Z} {w' : W} (hex : M.Exits e w B z w')
    (D : Finset 𝔸) :
    ∃ B₁ z₁ w₁, M.Exits e' w B₁ z₁ w₁ ∧ Res.mk B (z, w') = Res.mk B₁ (z₁, w₁) ∧
      Disjoint B₁ D :=
  Agree.proof_exit hE hA hh hj hnf hex D

section Dagger

variable {c c' : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
  {sc sc' sQ sQI D : Finset 𝔸} {g : W}

/-- A run of rounds of `c` that exits gives a run of `c'†` with the same outcome. -/
theorem RExits.agree (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs' : FunSupports (↑sc' : Set 𝔸) c') (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Agree (c x) (c' x) {h | (x, h) ∈ I}) (hD : supp g ∪ sQI ∪ sc' ⊆ D)
    {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} (h : M.RExits c D e w B y w') :
    ∀ x, e = c x → (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) →
      M.ExitsTo (Tree.dagger c' x) w (Res.mk B (y, w')) :=
  RExits.proof_agree hE hI hcs' hQI hc hcc hD h

/-- `𝓓` is carried by the permutations that fix `D`. -/
theorem LoopDiverges.smul (hE : M.Equivariant) (hcs : FunSupports (↑sc : Set 𝔸) c)
    {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) (hD : sc ⊆ D) {x : X} {w : W}
    (h : M.LoopDiverges c D x w) : M.LoopDiverges c D (π • x) (π • w) :=
  LoopDiverges.proof_smul hE hcs hπ hD h

/-- A run of rounds of `c` that diverges gives one of `c'`. -/
theorem LoopDiverges.agree (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Agree (c x) (c' x) {h | (x, h) ∈ I}) (hD : supp g ∪ sQI ∪ sc ⊆ D)
    {x : X} {w : W} (h : M.LoopDiverges c D x w) (hgood : ∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) :
    M.LoopDiverges c' D x w :=
  LoopDiverges.proof_agree hE hcs hQI hc hcc hD h hgood

theorem Agree.dagger_aux (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hcs' : FunSupports (↑sc' : Set 𝔸) c')
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Agree (c x) (c' x) {h | (x, h) ∈ I}) {x : X} {h w : W} (hh : (x, h) ∈ I)
    (hj : SepAlg.Join h g w) :
    (∀ o, M.ExitsTo (Tree.dagger c x) w o → M.ExitsTo (Tree.dagger c' x) w o) ∧
      (M.Diverges (Tree.dagger c x) w → M.Diverges (Tree.dagger c' x) w) :=
  Agree.proof_dagger_aux hE hI hcs hcs' hQI hc hcc hh hj

/-- 3.8 (d): loops with bodies that agree under the invariant agree. -/
theorem Agree.dagger (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hcs' : FunSupports (↑sc' : Set 𝔸) c')
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Agree (c x) (c' x) {h | (x, h) ∈ I}) (x : X) :
    M.Agree (Tree.dagger c x) (Tree.dagger c' x) {h | (x, h) ∈ I} :=
  Agree.proof_dagger hE hI hcs hcs' hQ hQI hc hcc x

/-- 3.9: iteration with a variant. -/
theorem TripleTotal.dagger (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c) {ι : Type*} {r : ι → ι → Prop} (hwf : WellFounded r)
    {I : ι → Set (X × W)} {sU : Finset 𝔸} {sL : ι → Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hU : Supports (↑sU : Set 𝔸) {p | ∃ n, p ∈ I n})
    (hL : ∀ n, Supports (↑(sL n) : Set 𝔸) {p | ∃ m, r m n ∧ p ∈ I m})
    (hc : ∀ x n, M.TripleTotal (c x) {h | (x, h) ∈ I n}
      (sumPost Q {p | ∃ m, r m n ∧ p ∈ I m})) (x : X) (n : ι) :
    M.TripleTotal (Tree.dagger c x) {h | (x, h) ∈ I n} Q :=
  TripleTotal.proof_dagger hE hcs hwf hQ hU hL hc x n

end Dagger

end Machine

end SSA
