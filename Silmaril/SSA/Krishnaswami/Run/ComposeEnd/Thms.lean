module

public import Silmaril.SSA.Krishnaswami.Run.ComposeEnd.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.ComposeEnd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/ComposeEnd.lean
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

/-- The names of a step can be moved off any finite set. -/
theorem StepN.rename (hE : M.Equivariant) {c c' : Tree S.R X} {w w' : W} {B N : Finset 𝔸}
    (hs : M.StepN c w B N c' w') (D : Finset 𝔸) :
    ∃ ρ : FinPerm 𝔸, M.StepN c w (B.map ρ.toEmbedding) (N.map ρ.toEmbedding) (ρ • c') (ρ • w') ∧
      Disjoint (B.map ρ.toEmbedding) D :=
  StepN.proof_rename hE hs D

theorem Step.rename (hE : M.Equivariant) {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (hs : M.Step c w B c' w') (D : Finset 𝔸) :
    ∃ ρ : FinPerm 𝔸, M.Step c w (B.map ρ.toEmbedding) (ρ • c') (ρ • w') ∧
      Disjoint (B.map ρ.toEmbedding) D :=
  Step.proof_rename hE hs D

theorem ReachesAv.reaches {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    (h : M.ReachesAv D c w c' w') : M.Reaches c w c' w' :=
  ReachesAv.proof_reaches h

theorem ReachesAv.smul (hM : M.Equivariant) {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    (h : M.ReachesAv D c w c' w') (π : FinPerm 𝔸) :
    M.ReachesAv (D.map π.toEmbedding) (π • c) (π • w) (π • c') (π • w') :=
  ReachesAv.proof_smul hM h π

/-- 3.3, for a finite run: there is a run whose names avoid `D`, to a renaming of the same
configuration. -/
theorem Reaches.avoiding (hE : M.Equivariant) {c c' : Tree S.R X} {w w' : W}
    (h : M.Reaches c w c' w') (D : Finset 𝔸) :
    ∃ π : FinPerm 𝔸, M.ReachesAv D c w (π • c') (π • w') :=
  Reaches.proof_avoiding hE h D

theorem Halts.step {P : S.Act → W → Prop} {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (hs : M.Step c w B c' w') (h : M.Halts P c' w') : M.Halts P c w :=
  Halts.proof_step hs h

/-- A run to a node with `P` can be taken with names avoiding `D`. -/
theorem Halts.avoiding (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) {c : Tree S.R X} {w : W}
    (h : M.Halts P c w) (D : Finset 𝔸) :
    ∃ c' w' a κ, M.ReachesAv D c w c' w' ∧ c' = Tree.node a κ ∧ P a w' :=
  Halts.proof_avoiding hE hP h D

theorem Diverges.unfold {c : Tree S.R X} {w : W} (h : M.Diverges c w) :
    c = ⊥ ∨ ∃ B c' w', M.Step c w B c' w' ∧ M.Diverges c' w' :=
  Diverges.proof_unfold h

theorem Diverges.step {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸}
    (hs : M.Step c w B c' w') (h : M.Diverges c' w') : M.Diverges c w :=
  Diverges.proof_step hs h

/-! ## Composition -/

/-- A finite run of `c` with names avoiding `d` is a run of `c ; d`. -/
theorem ReachesAv.bind {sd D : Finset 𝔸} {d : X → Tree S.R Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) {c c' : Tree S.R X} {w w' : W}
    (h : M.ReachesAv D c w c' w') (hD : sd ⊆ D) :
    M.Reaches (Tree.bind c d) w (Tree.bind c' d) w' :=
  ReachesAv.proof_bind hd h hD

theorem Halts.bind_left (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w : W}
    (h : M.Halts P c w) : M.Halts P (Tree.bind c d) w := by
  obtain ⟨c', w', a, κ, hav, rfl, hPa⟩ := h.avoiding hE hP sd
  exact ⟨_, w', a, _, hav.bind hd (Finset.Subset.refl _), Tree.bind_node a κ d, hPa⟩

theorem Halts.bind_right {P : S.Act → W → Prop} {sd : Finset 𝔸} {d : X → Tree S.R Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.Exits c w B x w') (hB : Disjoint B sd) (h' : M.Halts P (d x) w') :
    M.Halts P (Tree.bind c d) w :=
  Halts.proof_bind_right hd h hB h'

theorem ReachesAv.halts_of_bind {P : S.Act → W → Prop} {d : X → Tree S.R Y}
    {D s : Finset 𝔸} {c : Tree S.R X} {w w'' : W} {e'' : Tree S.R Y} {a : S.Act}
    {κ' : S.R a → Tree S.R Y} (h : M.ReachesAv D (Tree.bind c d) w e'' w'')
    (he'' : e'' = Tree.node a κ') (hP : P a w'') (hs : Supports (↑s : Set 𝔸) c) (hsD : s ⊆ D) :
    M.Halts P c w ∨ ∃ B₁ x w', M.Exits c w B₁ x w' ∧ Disjoint B₁ D ∧ M.Halts P (d x) w' :=
  ReachesAv.proof_halts_of_bind h he'' hP hs hsD

/-- 3.4 (a) for a run that reaches a node with `P`. -/
theorem Halts.of_bind (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) {d : X → Tree S.R Y}
    {s : Finset 𝔸} {c : Tree S.R X} (hs : Supports (↑s : Set 𝔸) c) {w : W}
    (h : M.Halts P (Tree.bind c d) w) (D : Finset 𝔸) :
    M.Halts P c w ∨ ∃ B₁ x w', M.Exits c w B₁ x w' ∧ Disjoint B₁ D ∧ M.Halts P (d x) w' :=
  Halts.proof_of_bind hE hP hs h D

theorem Diverges.bind_left (hE : M.Equivariant) {sd : Finset 𝔸} {d : X → Tree S.R Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w : W} (h : M.Diverges c w) :
    M.Diverges (Tree.bind c d) w :=
  Diverges.proof_bind_left hE hd h

theorem Diverges.bind_right {sd : Finset 𝔸} {d : X → Tree S.R Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.Exits c w B x w') (hB : Disjoint B sd) (h' : M.Diverges (d x) w') :
    M.Diverges (Tree.bind c d) w :=
  Diverges.proof_bind_right hd h hB h'

/-- 3.4 (a) for a run that diverges. -/
theorem Diverges.of_bind (hE : M.Equivariant) {d : X → Tree S.R Y}
    {s : Finset 𝔸} {c : Tree S.R X} (hs : Supports (↑s : Set 𝔸) c) {w : W}
    (h : M.Diverges (Tree.bind c d) w) (D : Finset 𝔸) :
    M.Diverges c w ∨ ∃ B₁ x w', M.Exits c w B₁ x w' ∧ Disjoint B₁ D ∧ M.Diverges (d x) w' :=
  Diverges.proof_of_bind hE hs h D

end Machine

end SSA
