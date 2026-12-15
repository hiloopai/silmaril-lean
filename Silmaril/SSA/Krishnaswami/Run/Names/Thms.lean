module

public import Silmaril.SSA.Krishnaswami.Run.Names.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Names

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Names.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

variable {M}

theorem ExitsAv.mono {D D' : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsAv D c w B x w') (hD : D' ⊆ D) : M.ExitsAv D' c w B x w' :=
  ExitsAv.proof_mono h hD

theorem ExitsAv.disjoint {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsAv D c w B x w') : Disjoint B D :=
  ExitsAv.proof_disjoint h

theorem ExitsAv.smul (hM : M.Equivariant) {D : Finset 𝔸} {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} (h : M.ExitsAv D c w B x w') (π : FinPerm 𝔸) :
    M.ExitsAv (D.map π.toEmbedding) (π • c) (π • w) (B.map π.toEmbedding) (π • x) (π • w') :=
  ExitsAv.proof_smul hM h π

/-- 3.3, for a run that exits: there is a run with the same outcome whose names avoid `D` and
the names shown earlier.  The names of a step are moved to names that occur nowhere in the
run, by a permutation that moves nothing else; so it fixes the outcome, whatever names the
outcome has. -/
theorem Exits.avoiding (hE : M.Equivariant) {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} (h : M.Exits c w B x w') (D : Finset 𝔸) :
    ∃ B₁ x₁ w₁, M.ExitsAv D c w B₁ x₁ w₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) :=
  Exits.proof_avoiding hE h D

/-- An outcome of a run that exits has a representative, with a run, whose names avoid any
finite set. -/
theorem Exits.exists_rep_disjoint (hE : M.Equivariant) {c : Tree S.R X}
    {w w' : W} {B : Finset 𝔸} {x : X} (h : M.Exits c w B x w') (D : Finset 𝔸) :
    ∃ B₁ x₁ w₁, M.Exits c w B₁ x₁ w₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ D := by
  obtain ⟨B₁, x₁, w₁, hav, heq⟩ := h.avoiding hE D
  exact ⟨B₁, x₁, w₁, hav.exits, heq, hav.disjoint⟩

end Machine

end SSA
