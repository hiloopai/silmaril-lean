module

public import Silmaril.SSA.Krishnaswami.Run.Support.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Support.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Tree

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X : Type u} [MulAction (FinPerm 𝔸) X]

theorem proof_smul_sub_of_fixes (π : FinPerm 𝔸) (t : Tree S.R X) (a : S.Act) (b : S.R a)
    (ht : π • t = t) (ha : π • a = a) (hb : (π • (b : S.Ret a.kind) : S.Ret a.kind) = b) :
    π • t.sub a b = t.sub a b := by
  refine ext ?_
  change Raw.perm π (Raw.child t.val ⟨a, b⟩) = Raw.child t.val ⟨a, b⟩
  rw [← Raw.child_perm_permStep, Raw.permStep_eq_self π a b ha hb]
  exact congrArg (fun r => Raw.child r ⟨a, b⟩) (congrArg val ht)

theorem proof_supports_node_act {s : Set 𝔸} {a : S.Act} {κ : S.R a → Tree S.R X}
    (h : Supports s (node a κ)) : Supports s a := by
  intro π hπ
  have := h π hπ
  rw [smul_node] at this
  exact node_act_inj this

end Tree

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

variable {M}

theorem StepN.proof_supports {c c' : Tree S.R X} {w w' : W} {B N s : Finset 𝔸}
    (h : M.StepN c w B N c' w') (hs : Supports (↑s : Set 𝔸) c) :
    Supports (↑(s ∪ N) : Set 𝔸) c' := by
  obtain ⟨a, κ, O, b, rfl, -, -, -, -, -, rfl, rfl⟩ := h
  intro π hπ
  have hc : π • Tree.node a κ = Tree.node a κ :=
    hs π fun e he => hπ e (by simp [Finset.mem_coe.1 he])
  have hπa : π • a = a :=
    Tree.proof_supports_node_act hs π fun e he => hπ e (by simp [Finset.mem_coe.1 he])
  have hπb : π • b = b := smul_eq_of_fixes_supp fun e he =>
    hπ e (by rw [supp_prod]; simp [he])
  have := Tree.proof_smul_sub_of_fixes π (Tree.node a κ) a b hc hπa hπb
  rwa [Tree.node_sub] at this

theorem StepN.proof_names_subset (hM : M.NoInvent) {c c' : Tree S.R X} {w w' : W} {B N s : Finset 𝔸}
    (h : M.StepN c w B N c' w') (hs : Supports (↑s : Set 𝔸) c) : N ⊆ s ∪ supp w ∪ B := by
  obtain ⟨a, κ, O, b, rfl, hstep, hmem, -, -, -, rfl, rfl⟩ := h
  have ha : supp a ⊆ s := supp_subset (Tree.proof_supports_node_act hs)
  have ho := hM a w O hstep _ hmem
  rw [Res.supp_mk] at ho
  intro e he
  by_cases heB : e ∈ B
  · simp [heB]
  · have := ho (Finset.mem_sdiff.2 ⟨he, heB⟩)
    rcases Finset.mem_union.1 this with h1 | h1
    · simp [ha h1]
    · simp [h1]

theorem Step.proof_supports (hM : M.NoInvent) {c c' : Tree S.R X} {w w' : W} {B s : Finset 𝔸}
    (h : M.Step c w B c' w') (hs : Supports (↑s : Set 𝔸) c) :
    Supports (↑(s ∪ supp w ∪ B) : Set 𝔸) c' ∧ supp w' ⊆ s ∪ supp w ∪ B := by
  obtain ⟨N, h⟩ := h.stepN
  have hN := h.proof_names_subset hM hs
  refine ⟨fun π hπ => h.proof_supports hs π fun e he => hπ e ?_, h.supp_state.trans hN⟩
  rcases Finset.mem_union.1 (Finset.mem_coe.1 he) with h1 | h1
  · simp [h1]
  · exact Finset.mem_coe.2 (hN h1)

theorem Exits.proof_supp_subset_union (hM : M.NoInvent) {c : Tree S.R X} {w w' : W} {B s : Finset 𝔸}
    {x : X} (h : M.Exits c w B x w') (hs : Supports (↑s : Set 𝔸) c) :
    supp (x, w') ⊆ s ∪ supp w ∪ B := by
  induction h generalizing s with
  | ret x w =>
    have hx : supp x ⊆ s := supp_subset fun π hπ => by
      have := hs π hπ
      rw [Tree.smul_ret] at this
      exact Tree.ret_inj this
    rw [supp_prod]
    intro e he
    rcases Finset.mem_union.1 he with h1 | h1
    · simp [hx h1]
    · simp [h1]
  | step hstep _ ih =>
    obtain ⟨hc', hw'⟩ := hstep.proof_supports hM hs
    refine (ih hc').trans ?_
    intro e he
    simp only [Finset.mem_union] at he ⊢
    rcases he with ((((h1 | h1) | h1) | h1) | h1)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inl h1)
    · have := hw' h1
      simp only [Finset.mem_union] at this
      rcases this with (h2 | h2) | h2
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1)

theorem Exits.proof_supp_subset (hM : M.NoInvent) {c : Tree S.R X} {w w' : W} {B s : Finset 𝔸}
    {x : X} (h : M.Exits c w B x w') (hs : Supports (↑s : Set 𝔸) c) :
    supp (Res.mk B (x, w')) ⊆ s ∪ supp w := by
  rw [Res.supp_mk]
  intro e he
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
  have := h.proof_supp_subset_union hM hs h1
  simp only [Finset.mem_union] at this ⊢
  rcases this with h3 | h3
  · exact h3
  · exact (h2 h3).elim

end Machine

end SSA
