module

public import Silmaril.SSA.Krishnaswami.Run.Behave.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Behave

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Behave.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

/-! ### Change of representative -/

/-- If `ν∅. p'` has the representative `(B, p)`, then `p = p'`, and `B` has no name of `p`. -/
theorem _root_.SSA.Nom.Res.eq_of_mk_eq_mk_empty {Z : Type*} [Nominal 𝔸 Z] {B : Finset 𝔸}
    {p p' : Z} (h : Res.mk B p = Res.mk ∅ p') : p = p' ∧ Disjoint B (supp p) :=
  _root_.SSA.Nom.Res.proof_eq_of_mk_eq_mk_empty h

/-- The support clause of `Ψ_nb` does not depend on the representative.  Uses (W1). -/
theorem nb_rep (hW1 : NomSepAlg.W1 𝔸 W) {D₀ B B₁ : Finset 𝔸} {x x₁ : X} {w' w₁ h g h₁ : W}
    (heq : Res.mk B (x, w') = Res.mk B₁ (x₁, w₁)) (hB : Disjoint B (D₀ ∪ supp h ∪ supp g))
    (hB₁ : Disjoint B₁ (D₀ ∪ supp h ∪ supp g)) (hj : SepAlg.Join h₁ g w₁)
    (hs : supp (x₁, h₁) ⊆ D₀ ∪ supp h ∪ B₁) :
    ∃ h', SepAlg.Join h' g w' ∧ supp (x, h') ⊆ D₀ ∪ supp h ∪ B :=
  proof_nb_rep hW1 heq hB hB₁ hj hs

/-! ### 4.2 (c) -/

theorem OneOut.congr {c c' : Tree S.R X} {w : W} (h : M.out c w = M.out c' w)
    (hc : M.OneOut c w) : M.OneOut c' w :=
  OneOut.proof_congr h hc

theorem RoOut.congr {c c' : Tree S.R X} {w : W} (h : M.out c w = M.out c' w)
    (hc : M.RoOut c w) : M.RoOut c' w :=
  RoOut.proof_congr h hc

theorem Det.of_agree {c c' : Tree S.R X} {P : Set W} (h : M.Det c P) (hA : M.Agree c c' P) :
    M.Det c' P := fun h₀ hh g w hj => (h h₀ hh g w hj).congr (hA h₀ hh g w hj)

theorem Ro.of_agree {c c' : Tree S.R X} {P : Set W} (h : M.Ro c P) (hA : M.Agree c c' P) :
    M.Ro c' P := fun h₀ hh g w hj => (h h₀ hh g w hj).congr (hA h₀ hh g w hj)

theorem Nb.of_agree (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {D₀ : Finset 𝔸} {c c' : Tree S.R X} {P : Set W} (h : M.Nb D₀ c P) (hA : M.Agree c c' P) :
    M.Nb D₀ c' P :=
  Nb.proof_of_agree hE hW1 h hA

/-! ### 4.2 (d) -/

theorem Det.frame {c : Tree S.R X} {P : Set W} (h : M.Det c P) (F : Set W) :
    M.Det c (SepAlg.star P F) := by
  rintro h₀ ⟨h₁, f, hh, -, hjhf⟩ g w hj
  obtain ⟨fg, -, hjw⟩ := SepAlg.join_assoc hjhf hj
  exact h h₁ hh fg w hjw

theorem Ro.frame {c : Tree S.R X} {P : Set W} (h : M.Ro c P) (F : Set W) :
    M.Ro c (SepAlg.star P F) := by
  rintro h₀ ⟨h₁, f, hh, -, hjhf⟩ g w hj
  obtain ⟨fg, -, hjw⟩ := SepAlg.join_assoc hjhf hj
  exact h h₁ hh fg w hjw

theorem Nb.frame (hW1 : NomSepAlg.W1 𝔸 W) {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    (h : M.Nb D₀ c P) (F : Set W) : M.Nb D₀ c (SepAlg.star P F) :=
  Nb.proof_frame hW1 h F

end Machine

end SSA
