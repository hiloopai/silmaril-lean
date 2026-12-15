module

public import Silmaril.SSA.Krishnaswami.Run.Compose.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Compose.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Tree

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y]

theorem proof_supports_bind {s t : Set 𝔸} {c : Tree S.R X} {d : X → Tree S.R Y}
    (hc : Supports s c) (hd : FunSupports t d) : Supports (s ∪ t) (bind c d) := by
  intro π hπ
  rw [smul_bind, hc π fun a ha => hπ a (Or.inl ha)]
  congr 1
  funext x
  rw [hd π (fun a ha => hπ a (Or.inr ha)), smul_inv_smul]

end Tree

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem StepN.proof_bind {sd : Finset 𝔸} {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d)
    {c c' : Tree S.R X} {w w' : W} {B N : Finset 𝔸} (h : M.StepN c w B N c' w')
    (hB : Disjoint B sd) : M.StepN (Tree.bind c d) w B N (Tree.bind c' d) w' := by
  obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, ⟨s₁, hs₁, hd₁⟩, hdis, rfl, rfl⟩ := h
  refine ⟨a, fun r => Tree.bind (κ r) d, O, b, Tree.bind_node a κ d, hstep, hmem, hsub,
    ⟨s₁ ∪ sd, ?_, Finset.disjoint_union_right.2 ⟨hd₁, hB⟩⟩, hdis, rfl, rfl⟩
  rw [Finset.coe_union]
  exact Tree.proof_supports_bind hs₁ hd

theorem Step.proof_bind {sd : Finset 𝔸} {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d)
    {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸} (h : M.Step c w B c' w')
    (hB : Disjoint B sd) : M.Step (Tree.bind c d) w B (Tree.bind c' d) w' := by
  obtain ⟨N, h⟩ := h.stepN
  exact (h.proof_bind hd hB).step

theorem StepN.proof_of_bind_node {d : X → Tree S.R Y} {a : S.Act} {κ : S.R a → Tree S.R X}
    {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) (Tree.node a κ)) {w w' : W} {B N : Finset 𝔸}
    {e' : Tree S.R Y} (h : M.StepN (Tree.bind (Tree.node a κ) d) w B N e' w')
    (hB : Disjoint B s) :
    ∃ b, e' = Tree.bind (κ b) d ∧ M.StepN (Tree.node a κ) w B N (κ b) w' := by
  obtain ⟨a₂, κ₂, O, b, he, hstep, hmem, hsub, -, hdis, rfl, rfl⟩ := h
  rw [Tree.bind_node] at he
  obtain rfl := Tree.node_act_inj he
  obtain rfl := Tree.node_inj he
  exact ⟨b, rfl, a, κ, O, b, rfl, hstep, hmem, hsub, ⟨s, hs, hB⟩, hdis, rfl, rfl⟩

theorem Exits.proof_bind {sd : Finset 𝔸} {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d)
    {c : Tree S.R X} {w w' w'' : W} {B B' : Finset 𝔸} {x : X} {y : Y}
    (h : M.Exits c w B x w') (hB : Disjoint B sd) (h' : M.Exits (d x) w' B' y w'') :
    M.Exits (Tree.bind c d) w (B ∪ B') y w'' := by
  induction h with
  | ret x w =>
    rw [Tree.ret_bind, Finset.empty_union]
    exact h'
  | step hs _ ih =>
    rw [Finset.disjoint_union_left] at hB
    rw [Finset.union_assoc]
    exact Exits.step (hs.proof_bind hd hB.1) (ih hB.2 h')

theorem ExitsAv.proof_of_bind {d : X → Tree S.R Y} {D s : Finset 𝔸} {c : Tree S.R X}
    {w w'' : W} {B : Finset 𝔸} {y : Y} (h : M.ExitsAv D (Tree.bind c d) w B y w'')
    (hs : Supports (↑s : Set 𝔸) c) (hsD : s ⊆ D) :
    ∃ B₁ x w' B₂, M.Exits c w B₁ x w' ∧ M.Exits (d x) w' B₂ y w'' ∧ B = B₁ ∪ B₂ := by
  generalize he : Tree.bind c d = e at h
  induction h generalizing c s with
  | ret D y w =>
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at he
      exact (Tree.bot_ne_ret y he).elim
    · rw [Tree.ret_bind] at he
      exact ⟨∅, x, w, ∅, Exits.ret x w, he ▸ Exits.ret y w, by simp⟩
    · rw [Tree.bind_node] at he
      exact (Tree.ret_ne_node y a _ he.symm).elim
  | @step D e e' w w₁ w'' B₀ N B' y hstep hdis hrest ih =>
    subst he
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hstep
      exact (M.not_step_bot hstep.step).elim
    · rw [Tree.ret_bind] at hstep
      exact ⟨∅, x, w, B₀ ∪ B', Exits.ret x w, Exits.step hstep.step hrest.exits, by simp⟩
    · obtain ⟨b, rfl, hstep'⟩ := hstep.proof_of_bind_node hs (hdis.mono_right hsD)
      obtain ⟨B₁, x, w', B₂, h1, h2, rfl⟩ := ih (hstep'.supports hs)
        (Finset.union_subset_union (hsD.trans Finset.subset_union_left)
          (Finset.Subset.refl _)) rfl
      exact ⟨B₀ ∪ B₁, x, w', B₂, Exits.step hstep'.step h1, h2,
        (Finset.union_assoc _ _ _).symm⟩

end Machine

end SSA
