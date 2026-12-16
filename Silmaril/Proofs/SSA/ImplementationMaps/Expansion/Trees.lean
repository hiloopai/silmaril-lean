module

public import Silmaril.SSA.ImplementationMaps.Expansion.Defs

/-! Leastness, sequencing and iteration for Krishnaswami's action replacement. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Tree OmegaCompletePartialOrder Dom

variable {S T : ActSig} {X Y Z : Type} (C : Code S T) (j : Tree S.R X → Z)

theorem round_bot : round C j ⊥ = ⊥ := by
  simp [round, bot_ne_node, bot_ne_ret]

theorem round_ret (x : X) : round C j (ret x) = ret (.inl x) := by
  have h : ∃ z, (ret x : Tree S.R X) = ret z := ⟨x, rfl⟩
  have eq := ret_inj h.choose_spec
  simp [round, ret_ne_node, h, ← eq]

theorem round_node (a : S.Act) (k : S.R a → Tree S.R X) :
    round C j (node a k) = Tree.bind (C a) fun b => ret (.inr (j (k b))) := by
  have h : ∃ a' k', node a k = node a' k' := ⟨a, k, rfl⟩
  have eq := node_act_inj h.choose_spec.choose_spec
  rw [round, dite_eq_left h, ← eq]
  simp only [node_sub]

theorem unfold_node (φ : Z → Tree T.R X) (a : S.Act) (k : S.R a → Tree S.R X) :
    Tree.bind (round C j (node a k)) (Sum.elim ret φ) = Tree.bind (C a) (fun b => φ (j (k b))) := by
  rw [round_node, Tree.bind_assoc]
  simp only [ret_bind, Sum.elim_inr]

theorem expand_bot : expand C (⊥ : Tree S.R X) = ⊥ := by
  rw [expand, dagger_fix, round_bot, bot_bind]

theorem expand_ret (x : X) : expand C (ret x) = ret x := by
  rw [expand, dagger_fix, round_ret, ret_bind]; rfl

theorem expand_node (a : S.Act) (k : S.R a → Tree S.R X) :
    expand C (node a k) = Tree.bind (C a) fun b => expand C (k b) := by
  rw [expand, dagger_fix, unfold_node]; rfl

theorem expand_op (a : S.Act) : expand C (op a) = C a := by
  simp only [op, expand_node, expand_ret, bind_ret]

theorem expand_id (e : Tree S.R X) : expand Tree.op e = e := by
  refine eq_of_bisim (fun x y => x = expand Tree.op y) ?_ rfl
  rintro _ e rfl
  rcases Tree.cases e with rfl | ⟨x, rfl⟩ | ⟨a, k, rfl⟩
  · exact Or.inl (expand_bot _)
  · exact Or.inl (expand_ret _ x)
  · rw [expand_node, ← node_eq_bind]
    exact .inr (.inr (.inr ⟨a, _, _, rfl, rfl, fun _ => rfl⟩))

theorem expand_le (φ : Tree S.R X → Tree T.R X)
    (hr : ∀ x, ret x ≤ φ (ret x))
    (hn : ∀ a k, Tree.bind (C a) (fun b => φ (k b)) ≤ φ (node a k)) (e : Tree S.R X) :
    expand C e ≤ φ e := by
  apply dagger_le
  intro t
  unfold dagF
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, k, rfl⟩
  · rw [round_bot, bot_bind]; exact bot_le
  · rw [round_ret, ret_bind]; exact hr x
  · rw [unfold_node]; exact hn a k

private noncomputable def stages : Chain (Tree S.R X → Tree T.R X) :=
  iterChain (dagF (round C id)) (dagF_cont _).monotone

private theorem limit : (expand C : Tree S.R X → Tree T.R X) = ωSup (stages C) :=
  lfp_eq _ _

private theorem bounded (n : ℕ) (e : Tree S.R X) : stages C n e ≤ expand C e := by
  rw [limit]; exact le_ωSup (stages C) n e

private theorem stages_node (n : ℕ) (a : S.Act) (k : S.R a → Tree S.R X) :
    stages C (n+1) (node a k) = Tree.bind (C a) (fun b => stages C n (k b)) := by
  rw [stages, iterChain_succ, dagF, unfold_node]; rfl

private theorem bound_limit (e : Tree S.R X) {v : Tree T.R X}
    (h : ∀ n, stages C n e ≤ v) : expand C e ≤ v := by
  rw [limit]
  exact ωSup_le _ _ h

private theorem stage_bind (n : ℕ) (k : X → Tree S.R Y) (f : X → Tree T.R Y)
    (h : ∀ x, stages C n (k x) ≤ f x) (e : Tree S.R X) :
    stages C n (Tree.bind e k) ≤ Tree.bind (expand C e) f := by
  induction n generalizing e with
  | zero => exact bot_le
  | succ n ih =>
    rcases Tree.cases e with rfl | ⟨x, rfl⟩ | ⟨a, l, rfl⟩
    · rw [bot_bind, expand_bot, bot_bind]
      exact (bounded C _ _).trans_eq (expand_bot C)
    · rw [ret_bind, expand_ret, ret_bind]; exact h x
    · rw [bind_node, stages_node, expand_node, Tree.bind_assoc]
      exact bind_mono_right _ (fun b => ih (fun x =>
        ((stages C).monotone (Nat.le_succ n) (k x)).trans (h x)) (l b))

theorem expand_bind (e : Tree S.R X) (k : X → Tree S.R Y) :
    expand C (Tree.bind e k) = Tree.bind (expand C e) (fun x => expand C (k x)) := by
  apply le_antisymm
  · exact bound_limit C _ (fun n => stage_bind C n k _ (fun x => bounded C n _) e)
  · change Tree.bind (Tree.dagger (round C id) e) _ ≤ _
    rw [dagger_bind]
    apply dagger_le _ (φ := fun t => expand C (Tree.bind t k))
    intro t
    unfold dagF
    rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, l, rfl⟩
    · simp only [round_bot, bot_bind, expand_bot, le_refl]
    · simp only [round_ret, ret_bind, Sum.elim_inl, Tree.bind_assoc, bind_ret, le_refl]
    · simp only [round_node, Tree.bind_assoc, ret_bind, Sum.elim_inr, id_eq, bind_node,
        expand_node, le_refl]

private theorem silent_map {c : X → Tree S.R (Y ⊕ X)} {x x'} (h : Silent c x x') :
    Silent (fun t => expand C (c t)) x x' := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (by simp only [e, expand_ret]) ih

theorem expand_dagger (c : X → Tree S.R (Y ⊕ X)) (x : X) :
    expand C (Tree.dagger c x) = Tree.dagger (fun t => expand C (c t)) x := by
  let d := fun t => expand C (c t)
  apply le_antisymm
  · apply bound_limit
    intro n
    change stages C n (Tree.dagger c x) ≤ Tree.dagger d x
    induction n generalizing x with
    | zero => exact bot_le
    | succ n ih =>
      by_cases hz : Tree.dagger c x = ⊥
      · rw [hz]
        exact ((bounded C _ _).trans_eq (expand_bot C)).trans bot_le
      obtain ⟨z, hs, hn, eq⟩ := dagger_ne_bot hz
      have hs' : Silent d x z := silent_map C hs
      rw [eq, dagger_of_silent hs', dagger_fix c z, dagger_fix d z]
      change _ ≤ Tree.bind (expand C (c z)) _
      rcases Tree.cases (c z) with e | ⟨y, e⟩ | ⟨a, k, e⟩
      · rw [e, bot_bind, expand_bot, bot_bind]
        exact (bounded C _ _).trans_eq (expand_bot C)
      · cases y with
        | inl y =>
          rw [e, ret_bind, expand_ret, ret_bind]
          exact (bounded C _ _).trans_eq (expand_ret C y)
        | inr y => exact (hn y e).elim
      · rw [e, bind_node, stages_node, expand_node, Tree.bind_assoc]
        refine bind_mono_right _ fun b => stage_bind C n _ _ ?_ (k b)
        rintro (y | z)
        · exact (bounded C _ _).trans_eq (expand_ret C y)
        · exact ih z
  · apply dagger_le _ (φ := fun t => expand C (Tree.dagger c t))
    intro z
    unfold dagF
    rw [dagger_fix c z, expand_bind]
    refine bind_mono_right _ ?_
    rintro (y | z)
    · exact (expand_ret C y).ge
    · exact le_rfl

end SSA.Ref.ImplementationMaps.Proofs
