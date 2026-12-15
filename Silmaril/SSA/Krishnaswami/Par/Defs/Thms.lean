module

public import Silmaril.SSA.Krishnaswami.Par.Defs.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Defs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem ExitsD.mono {D D' : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsD D c w B x w') (hD : D' ⊆ D) : M.ExitsD D' c w B x w' :=
  ExitsD.proof_mono h hD

theorem ExitsD.disjoint {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsD D c w B x w') : Disjoint B D :=
  ExitsD.proof_disjoint h

theorem ExitsAv.exitsD {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsAv D c w B x w') : M.ExitsD D c w B x w' :=
  ExitsAv.proof_exitsD h

/-- Every outcome of a run that exits is the outcome of a run whose names are apart and
avoid `D`. -/
theorem Exits.exitsD (hE : M.Equivariant) {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} (h : M.Exits c w B x w') (D : Finset 𝔸) :
    ∃ B₁ x₁ w₁, M.ExitsD D c w B₁ x₁ w₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) := by
  obtain ⟨B₁, x₁, w₁, hav, heq⟩ := h.avoiding hE D
  exact ⟨B₁, x₁, w₁, hav.exitsD, heq⟩

theorem ReachesD.reaches {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (h : M.ReachesD D c w B c' w') : M.Reaches c w c' w' := by
  induction h with
  | refl D c w => exact Reaches.refl c w
  | step hs _ _ ih => exact Reaches.step hs ih

theorem ReachesD.disjoint {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (h : M.ReachesD D c w B c' w') : Disjoint B D :=
  ReachesD.proof_disjoint h

theorem ReachesD.trans {D : Finset 𝔸} {c c' c'' : Tree S.R X} {w w' w'' : W} {B B' : Finset 𝔸}
    (h : M.ReachesD D c w B c' w') (h' : M.ReachesD (D ∪ B) c' w' B' c'' w'') :
    M.ReachesD D c w (B ∪ B') c'' w'' :=
  ReachesD.proof_trans h h'

theorem Reaches.diverges {c c' : Tree S.R X} {w w' : W} (h : M.Reaches c w c' w')
    (hd : M.Diverges c' w') : M.Diverges c w := by
  induction h with
  | refl c w => exact hd
  | step hs _ ih => exact Diverges.step hs (ih hd)

theorem DivD.diverges {D : Finset 𝔸} {c : Tree S.R X} {w : W} (h : M.DivD D c w) :
    M.Diverges c w :=
  DivD.proof_diverges h

/-- A run that diverges can be taken with its names apart. -/
theorem Diverges.divD (hE : M.Equivariant) (hI : M.NoInvent) {c : Tree S.R X} {w : W}
    (h : M.Diverges c w) {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (D : Finset 𝔸) :
    M.DivD D c w :=
  Diverges.proof_divD hE hI h hs D

theorem DivD.step {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (hs : M.Step c w B c' w') (hd : Disjoint B D) (h : M.DivD (D ∪ B) c' w') : M.DivD D c w :=
  DivD.proof_step hs hd h

theorem DivD.unfold {D : Finset 𝔸} {c : Tree S.R X} {w : W} (h : M.DivD D c w) :
    c = ⊥ ∨ ∃ B c' w', M.Step c w B c' w' ∧ Disjoint B D ∧ M.DivD (D ∪ B) c' w' :=
  DivD.proof_unfold h

variable (M)

variable {M}

theorem PDiv.unfold {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w : W}
    (h : M.PDiv D c₁ c₂ w) : c₁ = ⊥ ∨ c₂ = ⊥ ∨
      ∃ B c₁' c₂' w', M.PStep c₁ c₂ w B c₁' c₂' w' ∧ Disjoint B D ∧ M.PDiv (D ∪ B) c₁' c₂' w' :=
  PDiv.proof_unfold h

theorem PDiv.step {D : Finset 𝔸} {c₁ c₁' : Tree S.R X} {c₂ c₂' : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} (hs : M.PStep c₁ c₂ w B c₁' c₂' w') (hd : Disjoint B D)
    (h : M.PDiv (D ∪ B) c₁' c₂' w') : M.PDiv D c₁ c₂ w :=
  PDiv.proof_step hs hd h

/-- The first thread alone diverges, so the pool does. -/
theorem DivD.pDiv_left {D : Finset 𝔸} {c₁ : Tree S.R X} {w : W} (h : M.DivD D c₁ w)
    (c₂ : Tree S.R Y) : M.PDiv D c₁ c₂ w :=
  DivD.proof_pDiv_left h c₂

/-- The second thread alone diverges, so the pool does. -/
theorem DivD.pDiv_right {D : Finset 𝔸} {c₂ : Tree S.R Y} {w : W} (h : M.DivD D c₂ w)
    (c₁ : Tree S.R X) : M.PDiv D c₁ c₂ w :=
  DivD.proof_pDiv_right h c₁

/-- The second thread runs for a while, and then the pool diverges. -/
theorem ReachesD.pDiv_right {D : Finset 𝔸} {c₂ c₂' : Tree S.R Y} {w w' : W} {B : Finset 𝔸}
    (h : M.ReachesD D c₂ w B c₂' w') {c₁ : Tree S.R X} (hd : M.PDiv (D ∪ B) c₁ c₂' w') :
    M.PDiv D c₁ c₂ w :=
  ReachesD.proof_pDiv_right h hd

/-- The first thread alone, beside a second that has ended. -/
theorem ExitsD.pExits_left {D : Finset 𝔸} {c₁ : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsD D c₁ w B x w') (y : Y) : M.PExits D c₁ (Tree.ret y) w B x y w' :=
  ExitsD.proof_pExits_left h y

/-- The second thread runs to its end, and then the first: this is a run of the pool. -/
theorem PExits.of_seq {D : Finset 𝔸} {c₂ : Tree S.R Y} {w w₂ : W} {B₂ : Finset 𝔸} {y : Y}
    (h₂ : M.ExitsD D c₂ w B₂ y w₂) {c₁ : Tree S.R X} {w' : W} {B₁ : Finset 𝔸} {x : X}
    (h₁ : M.ExitsD (D ∪ B₂) c₁ w₂ B₁ x w') : M.PExits D c₁ c₂ w (B₂ ∪ B₁) x y w' :=
  PExits.proof_of_seq h₂ h₁

end Machine

end SSA
