module

public import Silmaril.SSA.Krishnaswami.Model.Node.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.Node

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Node.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

/-- The subtree at a result is supported by a support of the node and the names of the
result. -/
theorem Tree.supports_node_sub {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]
    {s : Finset 𝔸} {a : S.Act} {κ : S.R a → Tree S.R X}
    (hs : Supports (↑s : Set 𝔸) (Tree.node a κ)) (b : S.R a) :
    Supports (↑(s ∪ supp (b : S.Ret a.kind)) : Set 𝔸) (κ b) :=
  Tree.proof_supports_node_sub hs b

/-- A node whose subtrees are one tree. -/
theorem Tree.supports_node_const {𝔸 : Type*} {S : ActSig.{u}}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]
    {s : Set 𝔸} {a : S.Act} {c : Tree S.R X} (ha : Supports s a) (hc : Supports s c) :
    Supports s (Tree.node a fun _ => c) :=
  Tree.proof_supports_node_const ha hc

theorem Tree.finSupp_ret {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X] (x : X) :
    Tree.FinSupp 𝔸 (Tree.ret x : Tree S.R X) :=
  ⟨supp x, fun π hπ => by rw [Tree.smul_ret, supp_supports x π hπ]⟩

theorem Tree.finSupp_node_const {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]
    (a : S.Act) {c : Tree S.R X} (hc : Tree.FinSupp 𝔸 c) :
    Tree.FinSupp 𝔸 (Tree.node a fun _ => c) :=
  Tree.proof_finSupp_node_const a hc

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-! ## Steps and runs -/

/-- A step of a node. -/
theorem Step.node_inv {a : S.Act} {κ : S.R a → Tree S.R X} {w w' : W} {B : Finset 𝔸}
    {c' : Tree S.R X} (h : M.Step (Tree.node a κ) w B c' w') :
    ∃ (O : Set (Res 𝔸 (S.Ret a.kind × W))) (b : S.R a), M.step a w = some O ∧
      Res.mk B (b, w') ∈ O ∧ B ⊆ supp ((b : S.Ret a.kind), w') ∧ Avoids B (Tree.node a κ) ∧
      Disjoint B (supp w) ∧ c' = κ b :=
  Step.proof_node_inv h

/-- A run of a node that faults: its action faults, or a step is taken first. -/
theorem faults_node {a : S.Act} {κ : S.R a → Tree S.R X} {w : W}
    (h : M.Faults (Tree.node a κ) w) :
    M.step a w = none ∨ ∃ B c₁ w₁, M.Step (Tree.node a κ) w B c₁ w₁ ∧ M.Faults c₁ w₁ :=
  proof_faults_node h

/-- A run of a node that exits takes a step first. -/
theorem exits_node {a : S.Act} {κ : S.R a → Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.Exits (Tree.node a κ) w B x w') :
    ∃ B₁ B₂ c₁ w₁, M.Step (Tree.node a κ) w B₁ c₁ w₁ ∧ M.Exits c₁ w₁ B₂ x w' ∧
      B = B₁ ∪ B₂ :=
  proof_exits_node h

/-- A run of a node that diverges takes a step first. -/
theorem diverges_node {a : S.Act} {κ : S.R a → Tree S.R X} {w : W}
    (h : M.Diverges (Tree.node a κ) w) :
    ∃ B c₁ w₁, M.Step (Tree.node a κ) w B c₁ w₁ ∧ M.Diverges c₁ w₁ :=
  proof_diverges_node h

/-- A step with no private name, before an exit with none. -/
theorem Exits.step_empty {c c' : Tree S.R X} {w w' w'' : W} {x : X}
    (hs : M.Step c w ∅ c' w') (he : M.Exits c' w' ∅ x w'') : M.Exits c w ∅ x w'' := by
  have := Exits.step hs he
  rwa [Finset.empty_union] at this

/-- A step whose outcome has no private name. -/
theorem Step.node_empty {a : S.Act} {κ : S.R a → Tree S.R X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (Tree.node a κ)) {w w' : W}
    {O : Set (Res 𝔸 (S.Ret a.kind × W))} {b : S.R a} (hstep : M.step a w = some O)
    (hmem : Res.mk ∅ (b, w') ∈ O) : M.Step (Tree.node a κ) w ∅ (κ b) w' :=
  ⟨a, κ, O, b, rfl, hstep, hmem, Finset.empty_subset _, ⟨s, hs, Finset.disjoint_empty_left _⟩,
    Finset.disjoint_empty_left _, rfl⟩

/-- A step whose outcome has no private name, of a tree with a finite support. -/
theorem Step.node_fin {a : S.Act} {κ : S.R a → Tree S.R X}
    (hs : Tree.FinSupp 𝔸 (Tree.node a κ)) {w w' : W}
    {O : Set (Res 𝔸 (S.Ret a.kind × W))} {b : S.R a} (hstep : M.step a w = some O)
    (hmem : Res.mk ∅ (b, w') ∈ O) : M.Step (Tree.node a κ) w ∅ (κ b) w' :=
  let ⟨_, hs⟩ := hs
  Step.node_empty hs hstep hmem

/-- A node whose action faults. -/
theorem faults_node_none {a : S.Act} {κ : S.R a → Tree S.R X} {w : W}
    (h : M.step a w = none) : M.Faults (Tree.node a κ) w :=
  ⟨_, w, a, κ, Reaches.refl _ _, rfl, h⟩

/-- A step with no private name, before a fault. -/
theorem Faults.step_empty {a : S.Act} {κ : S.R a → Tree S.R X}
    {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) (Tree.node a κ)) {w w' : W}
    {O : Set (Res 𝔸 (S.Ret a.kind × W))} {b : S.R a} (hstep : M.step a w = some O)
    (hmem : Res.mk ∅ (b, w') ∈ O) (hf : M.Faults (κ b) w') : M.Faults (Tree.node a κ) w := by
  obtain ⟨c', w'', a', κ', hr, hc, hn⟩ := hf
  exact ⟨c', w'', a', κ', Reaches.step (Step.node_empty hs hstep hmem) hr, hc, hn⟩

/-! ## Pools -/

/-- A step of the first thread with no private name. -/
theorem PExits.left_empty {c₁ c₁' : Tree S.R X} {c₂ : Tree S.R Y} {D B : Finset 𝔸}
    {w w' w'' : W} {x : X} {y : Y} (hs : M.Step c₁ w ∅ c₁' w')
    (h : M.PExits D c₁' c₂ w' B x y w'') : M.PExits D c₁ c₂ w B x y w'' := by
  have := PExits.step (PStep.left (c₂ := c₂) hs) (Finset.disjoint_empty_left D)
    (by rwa [Finset.union_empty])
  rwa [Finset.empty_union] at this

/-- A step of the second thread with no private name. -/
theorem PExits.right_empty {c₁ : Tree S.R X} {c₂ c₂' : Tree S.R Y} {D B : Finset 𝔸}
    {w w' w'' : W} {x : X} {y : Y} (hs : M.Step c₂ w ∅ c₂' w')
    (h : M.PExits D c₁ c₂' w' B x y w'') : M.PExits D c₁ c₂ w B x y w'' := by
  have := PExits.step (PStep.right (c₁ := c₁) hs) (Finset.disjoint_empty_left D)
    (by rwa [Finset.union_empty])
  rwa [Finset.empty_union] at this

/-- A run of a pool that exits, when the first thread is a node: one of the threads steps. -/
theorem pExits_node {a : S.Act} {κ : S.R a → Tree S.R X} {c₂ : Tree S.R Y} {D B : Finset 𝔸}
    {w w' : W} {x : X} {y : Y} (h : M.PExits D (Tree.node a κ) c₂ w B x y w') :
    (∃ B₁ B' c₁' w₁, M.Step (Tree.node a κ) w B₁ c₁' w₁ ∧
        M.PExits (D ∪ B₁) c₁' c₂ w₁ B' x y w') ∨
      ∃ B₁ B' c₂' w₁, M.Step c₂ w B₁ c₂' w₁ ∧
        M.PExits (D ∪ B₁) (Tree.node a κ) c₂' w₁ B' x y w' :=
  proof_pExits_node h

/-- A run of a pool that exits, when the second thread has returned. -/
theorem pExits_node_ret {a : S.Act} {κ : S.R a → Tree S.R X} {y₀ : Y} {D B : Finset 𝔸}
    {w w' : W} {x : X} {y : Y}
    (h : M.PExits D (Tree.node a κ) (Tree.ret y₀ : Tree S.R Y) w B x y w') :
    ∃ B₁ B' c₁' w₁, M.Step (Tree.node a κ) w B₁ c₁' w₁ ∧
      M.PExits (D ∪ B₁) c₁' (Tree.ret y₀ : Tree S.R Y) w₁ B' x y w' := by
  rcases pExits_node h with h | ⟨_, _, _, _, hs, _⟩
  · exact h
  · exact (M.not_step_ret hs).elim

/-- A run of a pool that exits, when the first thread has returned and the second is a node. -/
theorem pExits_ret_node {x₀ : X} {a : S.Act} {κ : S.R a → Tree S.R Y} {D B : Finset 𝔸}
    {w w' : W} {x : X} {y : Y}
    (h : M.PExits D (Tree.ret x₀ : Tree S.R X) (Tree.node a κ) w B x y w') :
    ∃ B₁ B' c₂' w₁, M.Step (Tree.node a κ) w B₁ c₂' w₁ ∧
      M.PExits (D ∪ B₁) (Tree.ret x₀ : Tree S.R X) c₂' w₁ B' x y w' :=
  proof_pExits_ret_node h

/-- A run of a pool that exits, when both threads have returned. -/
theorem pExits_ret_ret {x₀ : X} {y₀ : Y} {D B : Finset 𝔸} {w w' : W} {x : X} {y : Y}
    (h : M.PExits D (Tree.ret x₀ : Tree S.R X) (Tree.ret y₀ : Tree S.R Y) w B x y w') :
    w' = w :=
  proof_pExits_ret_ret h

end Machine

/-- Finite supports of trees that are built from `ret` and nodes with one subtree. -/
macro "fin_supp" : tactic =>
  `(tactic| repeat (first | assumption | exact Tree.finSupp_ret _ | apply Tree.finSupp_node_const))

end SSA
