module

public import Silmaril.SSA.Krishnaswami.Run.Compose.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Compose

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Compose.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Tree

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y]

/-- `supp (c ; d) ⊆ supp c ∪ supp d`, for supports. -/
theorem supports_bind {s t : Set 𝔸} {c : Tree S.R X} {d : X → Tree S.R Y}
    (hc : Supports s c) (hd : FunSupports t d) : Supports (s ∪ t) (bind c d) :=
  proof_supports_bind hc hd

end Tree

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A step of `c` whose names avoid `d` is a step of `c ; d`. -/
theorem StepN.bind {sd : Finset 𝔸} {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d)
    {c c' : Tree S.R X} {w w' : W} {B N : Finset 𝔸} (h : M.StepN c w B N c' w')
    (hB : Disjoint B sd) : M.StepN (Tree.bind c d) w B N (Tree.bind c' d) w' :=
  StepN.proof_bind hd h hB

theorem Step.bind {sd : Finset 𝔸} {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d)
    {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸} (h : M.Step c w B c' w')
    (hB : Disjoint B sd) : M.Step (Tree.bind c d) w B (Tree.bind c' d) w' :=
  Step.proof_bind hd h hB

/-- A step of `(a ▹ κ) ; d` whose names avoid `a ▹ κ` is a step of `a ▹ κ`. -/
theorem StepN.of_bind_node {d : X → Tree S.R Y} {a : S.Act} {κ : S.R a → Tree S.R X}
    {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) (Tree.node a κ)) {w w' : W} {B N : Finset 𝔸}
    {e' : Tree S.R Y} (h : M.StepN (Tree.bind (Tree.node a κ) d) w B N e' w')
    (hB : Disjoint B s) :
    ∃ b, e' = Tree.bind (κ b) d ∧ M.StepN (Tree.node a κ) w B N (κ b) w' :=
  StepN.proof_of_bind_node hs h hB

theorem Step.of_bind_node {d : X → Tree S.R Y} {a : S.Act} {κ : S.R a → Tree S.R X}
    {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) (Tree.node a κ)) {w w' : W} {B : Finset 𝔸}
    {e' : Tree S.R Y} (h : M.Step (Tree.bind (Tree.node a κ) d) w B e' w') (hB : Disjoint B s) :
    ∃ b, e' = Tree.bind (κ b) d ∧ M.Step (Tree.node a κ) w B (κ b) w' := by
  obtain ⟨N, h⟩ := h.stepN
  obtain ⟨b, he, h'⟩ := h.of_bind_node hs hB
  exact ⟨b, he, h'.step⟩

/-- 3.4 (a), one direction: a run of `c` that exits, with names avoiding `d`, followed by a run
of `d x` that exits, is a run of `c ; d`. -/
theorem Exits.bind {sd : Finset 𝔸} {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d)
    {c : Tree S.R X} {w w' w'' : W} {B B' : Finset 𝔸} {x : X} {y : Y}
    (h : M.Exits c w B x w') (hB : Disjoint B sd) (h' : M.Exits (d x) w' B' y w'') :
    M.Exits (Tree.bind c d) w (B ∪ B') y w'' :=
  Exits.proof_bind hd h hB h'

/-- A run of `c ; d` that exits, with names avoiding a support of `c`, is a run of `c` that
exits followed by a run of `d x` that exits. -/
theorem ExitsAv.of_bind {d : X → Tree S.R Y} {D s : Finset 𝔸} {c : Tree S.R X}
    {w w'' : W} {B : Finset 𝔸} {y : Y} (h : M.ExitsAv D (Tree.bind c d) w B y w'')
    (hs : Supports (↑s : Set 𝔸) c) (hsD : s ⊆ D) :
    ∃ B₁ x w' B₂, M.Exits c w B₁ x w' ∧ M.Exits (d x) w' B₂ y w'' ∧ B = B₁ ∪ B₂ :=
  ExitsAv.proof_of_bind h hs hsD

/-- 3.4 (a), the other direction: a run of `c ; d` that exits has the outcome of a run of `c`
that exits, with names avoiding any given finite set, followed by a run of `d x` that
exits. -/
theorem Exits.of_bind (hE : M.Equivariant) {d : X → Tree S.R Y}
    {s : Finset 𝔸} {c : Tree S.R X} (hs : Supports (↑s : Set 𝔸) c) {w w'' : W} {B : Finset 𝔸}
    {y : Y} (h : M.Exits (Tree.bind c d) w B y w'') (D : Finset 𝔸) :
    ∃ B₁ x w' B₂ y₁ w₁, M.Exits c w B₁ x w' ∧ M.Exits (d x) w' B₂ y₁ w₁ ∧
      Disjoint (B₁ ∪ B₂) D ∧ Res.mk B (y, w'') = Res.mk (B₁ ∪ B₂) (y₁, w₁) := by
  obtain ⟨B', y₁, w₁, hav, heq⟩ := h.avoiding hE (D ∪ s)
  obtain ⟨B₁, x, w', B₂, h1, h2, rfl⟩ := hav.of_bind hs Finset.subset_union_right
  exact ⟨B₁, x, w', B₂, y₁, w₁, h1, h2, hav.disjoint.mono_right Finset.subset_union_left, heq⟩

end Machine

end SSA
