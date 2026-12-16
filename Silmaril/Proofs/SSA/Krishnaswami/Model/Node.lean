module

public import Silmaril.SSA.Krishnaswami.Model.Node.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Node.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

theorem Tree.proof_supports_node_sub {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]
    {s : Finset 𝔸} {a : S.Act} {κ : S.R a → Tree S.R X}
    (hs : Supports (↑s : Set 𝔸) (Tree.node a κ)) (b : S.R a) :
    Supports (↑(s ∪ supp (b : S.Ret a.kind)) : Set 𝔸) (κ b) := by
  intro π hπ
  have hπs : ∀ e ∈ (↑s : Set 𝔸), π e = e := fun e he => hπ e (by simp [Finset.mem_coe.1 he])
  have hπb : (π • (b : S.Ret a.kind) : S.Ret a.kind) = b :=
    smul_eq_of_fixes_supp fun e he => hπ e (by simp [he])
  have := Tree.smul_sub_of_fixes π (Tree.node a κ) a b (hs π hπs)
    (Tree.supports_node_act hs π hπs) hπb
  rwa [Tree.node_sub] at this

theorem Tree.proof_supports_node_const {𝔸 : Type*} {S : ActSig.{u}}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]
    {s : Set 𝔸} {a : S.Act} {c : Tree S.R X} (ha : Supports s a) (hc : Supports s c) :
    Supports s (Tree.node a fun _ => c) := by
  intro π hπ
  rw [Tree.smul_node_fixed π (ha π hπ)]
  congr 1
  funext _
  exact hc π hπ

theorem Tree.proof_finSupp_node_const {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]
    (a : S.Act) {c : Tree S.R X} (hc : Tree.FinSupp 𝔸 c) :
    Tree.FinSupp 𝔸 (Tree.node a fun _ => c) := by
  obtain ⟨s, hs⟩ := hc
  exact ⟨s ∪ supp a, Tree.proof_supports_node_const
    (fun π hπ => supp_supports a π fun b hb => hπ b (by simp [Finset.mem_coe.1 hb]))
    (fun π hπ => hs π fun b hb => hπ b (by simp [Finset.mem_coe.1 hb]))⟩

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem Step.proof_node_inv {a : S.Act} {κ : S.R a → Tree S.R X} {w w' : W} {B : Finset 𝔸}
    {c' : Tree S.R X} (h : M.Step (Tree.node a κ) w B c' w') :
    ∃ (O : Set (Res 𝔸 (S.Ret a.kind × W))) (b : S.R a), M.step a w = some O ∧
      Res.mk B (b, w') ∈ O ∧ B ⊆ supp ((b : S.Ret a.kind), w') ∧ Avoids B (Tree.node a κ) ∧
      Disjoint B (supp w) ∧ c' = κ b := by
  obtain ⟨a', κ', O, b, e, hstep, hmem, hsub, hav, hdw, rfl⟩ := h
  obtain rfl := Tree.node_act_inj e
  obtain rfl := Tree.node_inj e
  exact ⟨O, b, hstep, hmem, hsub, hav, hdw, rfl⟩

theorem proof_faults_node {a : S.Act} {κ : S.R a → Tree S.R X} {w : W}
    (h : M.Faults (Tree.node a κ) w) :
    M.step a w = none ∨ ∃ B c₁ w₁, M.Step (Tree.node a κ) w B c₁ w₁ ∧ M.Faults c₁ w₁ := by
  obtain ⟨c', w', a', κ', hr, hc, hn⟩ := h
  generalize hc₀ : Tree.node a κ = c₀ at hr
  cases hr with
  | refl =>
    subst hc₀
    obtain rfl := Tree.node_act_inj hc
    exact Or.inl hn
  | step hs hr' =>
    subst hc₀
    exact Or.inr ⟨_, _, _, hs, c', w', a', κ', hr', hc, hn⟩

theorem proof_exits_node {a : S.Act} {κ : S.R a → Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.Exits (Tree.node a κ) w B x w') :
    ∃ B₁ B₂ c₁ w₁, M.Step (Tree.node a κ) w B₁ c₁ w₁ ∧ M.Exits c₁ w₁ B₂ x w' ∧
      B = B₁ ∪ B₂ := by
  generalize hc₀ : Tree.node a κ = c₀ at h
  cases h with
  | ret x w => exact (Tree.ret_ne_node _ _ _ hc₀.symm).elim
  | step hs he =>
    subst hc₀
    exact ⟨_, _, _, _, hs, he, rfl⟩

theorem proof_diverges_node {a : S.Act} {κ : S.R a → Tree S.R X} {w : W}
    (h : M.Diverges (Tree.node a κ) w) :
    ∃ B c₁ w₁, M.Step (Tree.node a κ) w B c₁ w₁ ∧ M.Diverges c₁ w₁ := by
  obtain ⟨D, hD, hstep⟩ := h
  rcases hstep _ _ hD with h | ⟨B, c', w', hs, hD'⟩
  · exact (Tree.bot_ne_node a κ h.symm).elim
  · exact ⟨B, c', w', hs, D, hD', hstep⟩

theorem proof_pExits_node {a : S.Act} {κ : S.R a → Tree S.R X} {c₂ : Tree S.R Y} {D B : Finset 𝔸}
    {w w' : W} {x : X} {y : Y} (h : M.PExits D (Tree.node a κ) c₂ w B x y w') :
    (∃ B₁ B' c₁' w₁, M.Step (Tree.node a κ) w B₁ c₁' w₁ ∧
        M.PExits (D ∪ B₁) c₁' c₂ w₁ B' x y w') ∨
      ∃ B₁ B' c₂' w₁, M.Step c₂ w B₁ c₂' w₁ ∧
        M.PExits (D ∪ B₁) (Tree.node a κ) c₂' w₁ B' x y w' := by
  generalize hc₀ : Tree.node a κ = c₀ at h
  cases h with
  | ret D x y w => exact (Tree.ret_ne_node _ _ _ hc₀.symm).elim
  | step hps hd hrest =>
    subst hc₀
    cases hps with
    | left hs => exact Or.inl ⟨_, _, _, _, hs, hrest⟩
    | right hs => exact Or.inr ⟨_, _, _, _, hs, hrest⟩

theorem proof_pExits_ret_node {x₀ : X} {a : S.Act} {κ : S.R a → Tree S.R Y} {D B : Finset 𝔸}
    {w w' : W} {x : X} {y : Y}
    (h : M.PExits D (Tree.ret x₀ : Tree S.R X) (Tree.node a κ) w B x y w') :
    ∃ B₁ B' c₂' w₁, M.Step (Tree.node a κ) w B₁ c₂' w₁ ∧
      M.PExits (D ∪ B₁) (Tree.ret x₀ : Tree S.R X) c₂' w₁ B' x y w' := by
  generalize hc₀ : Tree.node a κ = c₀ at h
  generalize hc₁ : (Tree.ret x₀ : Tree S.R X) = c₁ at h
  cases h with
  | ret D x y w => exact (Tree.ret_ne_node _ _ _ hc₀.symm).elim
  | step hps hd hrest =>
    subst hc₀ hc₁
    cases hps with
    | left hs => exact (M.not_step_ret hs).elim
    | right hs => exact ⟨_, _, _, _, hs, hrest⟩

theorem proof_pExits_ret_ret {x₀ : X} {y₀ : Y} {D B : Finset 𝔸} {w w' : W} {x : X} {y : Y}
    (h : M.PExits D (Tree.ret x₀ : Tree S.R X) (Tree.ret y₀ : Tree S.R Y) w B x y w') :
    w' = w := by
  generalize hc₁ : (Tree.ret x₀ : Tree S.R X) = c₁ at h
  generalize hc₂ : (Tree.ret y₀ : Tree S.R Y) = c₂ at h
  cases h with
  | ret D x y w => rfl
  | step hps hd hrest =>
    subst hc₁ hc₂
    cases hps with
    | left hs => exact (M.not_step_ret hs).elim
    | right hs => exact (M.not_step_ret hs).elim

end Machine

end SSA
