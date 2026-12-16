module

public import Silmaril.SSA.Krishnaswami9BA.Tree.Erases.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Erases.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

variable {Ob : Act → Prop}

theorem ErasesF.proof_mono {Q Q' : Tree R X → Tree R X → Prop} (hQ : ∀ c c', Q c c' → Q' c c')
    {c c' : Tree R X} (h : ErasesF Ob Q c c') : ErasesF Ob Q' c c' := by
  rcases h with h | h | ⟨a, κ, κ', ha, e, e', hκ⟩ | ⟨a, κ, ha, e, hκ, hf⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨a, κ, κ', ha, e, e', fun b => hQ _ _ (hκ b)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, κ, ha, e, fun b => hQ _ _ (hκ b), hf⟩))

namespace Erases

theorem proof_unfold {c c' : Tree R X} (h : Erases Ob c c') : ErasesF Ob (Erases Ob) c c' := by
  obtain ⟨Q, hQ, hstep⟩ := h
  exact (hstep c c' hQ).proof_mono fun d d' hd => ⟨Q, hd, hstep⟩

theorem proof_coind (Q : Tree R X → Tree R X → Prop)
    (hstep : ∀ c c', Q c c' → ErasesF Ob (fun d d' => Q d d' ∨ Erases Ob d d') c c')
    {c c' : Tree R X} (h : Q c c') : Erases Ob c c' :=
  ⟨fun d d' => Q d d' ∨ Erases Ob d d', Or.inl h, fun d d' hd => by
    rcases hd with hd | hd
    · exact hstep d d' hd
    · exact hd.proof_unfold.proof_mono fun _ _ h => Or.inr h⟩

theorem proof_fin {c c' : Tree R X} (h : Erases Ob c c') (hc : c' ≠ ⊥) : ObFin Ob c := by
  rcases h.proof_unfold with ⟨-, e⟩ | ⟨x, rfl, -⟩ | ⟨a, κ, κ', ha, rfl, -, -⟩ | ⟨a, κ, ha, rfl, -, hf⟩
  · exact (hc e).elim
  · exact .stop (not_isOb_ret x)
  · exact .stop (not_isOb_node ha κ)
  · exact .step ha (hf hc)

theorem proof_of_bot {c' : Tree R X} (h : Erases Ob (⊥ : Tree R X) c') : c' = ⊥ := by
  rcases h.proof_unfold with ⟨-, e⟩ | ⟨x, e, -⟩ | ⟨a, κ, κ', -, e, -⟩ | ⟨a, κ, -, e, -⟩
  · exact e
  · exact (bot_ne_ret x e).elim
  · exact (bot_ne_node a κ e).elim
  · exact (bot_ne_node a κ e).elim

theorem proof_of_ret {x : X} {c' : Tree R X} (h : Erases Ob (Tree.ret x : Tree R X) c') :
    c' = Tree.ret x := by
  rcases h.proof_unfold with ⟨e, -⟩ | ⟨y, e, e'⟩ | ⟨a, κ, κ', -, e, -⟩ | ⟨a, κ, -, e, -⟩
  · exact (bot_ne_ret x e.symm).elim
  · rw [e', ret_inj e]
  · exact (ret_ne_node x a κ e).elim
  · exact (ret_ne_node x a κ e).elim

theorem proof_of_node {a : Act} {κ : R a → Tree R X} {c' : Tree R X} (ha : ¬ Ob a)
    (h : Erases Ob (Tree.node a κ) c') :
    ∃ κ' : R a → Tree R X, c' = Tree.node a κ' ∧ ∀ b, Erases Ob (κ b) (κ' b) := by
  rcases h.proof_unfold with ⟨e, -⟩ | ⟨y, e, -⟩ | ⟨a', κ₁, κ', -, e, e', hκ⟩ | ⟨a', κ₁, ha', e, -⟩
  · exact (bot_ne_node a κ e.symm).elim
  · exact (ret_ne_node y a κ e.symm).elim
  · obtain rfl := node_act_inj e
    obtain rfl := node_inj e
    exact ⟨κ', e', hκ⟩
  · obtain rfl := node_act_inj e
    exact (ha ha').elim

theorem proof_of_ob {a : Act} {κ : R a → Tree R X} {c' : Tree R X} (ha : Ob a)
    (h : Erases Ob (Tree.node a κ) c') (b : R a) : Erases Ob (κ b) c' := by
  rcases h.proof_unfold with ⟨e, -⟩ | ⟨y, e, -⟩ | ⟨a', κ₁, κ', ha', e, -⟩ | ⟨a', κ₁, -, e, hκ, -⟩
  · exact (bot_ne_node a κ e.symm).elim
  · exact (ret_ne_node y a κ e.symm).elim
  · obtain rfl := node_act_inj e
    exact (ha' ha).elim
  · obtain rfl := node_act_inj e
    obtain rfl := node_inj e
    exact hκ b

theorem proof_eq_bot {c : Tree R X} (h : Erases Ob c ⊥) (hc : ¬ IsOb Ob c) : c = ⊥ := by
  rcases h.proof_unfold with ⟨e, -⟩ | ⟨y, -, e⟩ | ⟨a, κ, κ', -, -, e, -⟩ | ⟨a, κ, ha, e, -⟩
  · exact e
  · exact (bot_ne_ret y e).elim
  · exact (bot_ne_node a κ' e).elim
  · exact (hc ⟨a, κ, ha, e⟩).elim

theorem proof_eq_ret {c : Tree R X} {x : X} (h : Erases Ob c (Tree.ret x)) (hc : ¬ IsOb Ob c) :
    c = Tree.ret x := by
  rcases h.proof_unfold with ⟨-, e⟩ | ⟨y, e, e'⟩ | ⟨a, κ, κ', -, -, e, -⟩ | ⟨a, κ, ha, e, -⟩
  · exact (bot_ne_ret x e.symm).elim
  · rw [e, ret_inj e']
  · exact (ret_ne_node x a κ' e).elim
  · exact (hc ⟨a, κ, ha, e⟩).elim

theorem proof_eq_node {c : Tree R X} {a : Act} {κ' : R a → Tree R X}
    (h : Erases Ob c (Tree.node a κ')) (hc : ¬ IsOb Ob c) :
    ¬ Ob a ∧ ∃ κ : R a → Tree R X, c = Tree.node a κ ∧ ∀ b, Erases Ob (κ b) (κ' b) := by
  rcases h.proof_unfold with ⟨-, e⟩ | ⟨y, -, e⟩ | ⟨a₁, κ, κ₁, ha, e, e', hκ⟩ | ⟨a₁, κ, ha, e, -⟩
  · exact (bot_ne_node a κ' e.symm).elim
  · exact (ret_ne_node y a κ' e.symm).elim
  · obtain rfl := node_act_inj e'
    obtain rfl := node_inj e'
    exact ⟨ha, κ, e, hκ⟩
  · exact (hc ⟨a₁, κ, ha, e⟩).elim

end Erases

theorem ObFin.proof_bind_of_erases {c c' : Tree R X} (h : Erases Ob c c') (hc : c' ≠ ⊥)
    {f : X → Tree R Y} (hf : ∀ x, c' = ret x → ObFin Ob (f x)) : ObFin Ob (c.bind f) := by
  have hfin := h.proof_fin hc
  induction hfin with
  | stop hn =>
    rcases h.proof_unfold with ⟨-, e⟩ | ⟨x, rfl, e⟩ | ⟨a, κ, κ', ha, rfl, -, -⟩ | ⟨a, κ, ha, e, -⟩
    · exact (hc e).elim
    · rw [ret_bind]
      exact hf x e
    · rw [bind_node]
      exact .stop (not_isOb_node ha _)
    · exact (hn ⟨a, κ, ha, e⟩).elim
  | step ha _ ih =>
    rw [bind_node]
    exact .step ha fun b => ih b (h.proof_of_ob ha b)

theorem Erases.proof_bind {c c' : Tree R X} (h : Erases Ob c c') {f f' : X → Tree R Y}
    (hf : ∀ x, Erases Ob (f x) (f' x)) : Erases Ob (c.bind f) (c'.bind f') := by
  refine Erases.proof_coind
    (fun d d' => ∃ c c' : Tree R X, Erases Ob c c' ∧ d = c.bind f ∧ d' = c'.bind f') ?_
    ⟨c, c', h, rfl, rfl⟩
  rintro d d' ⟨c, c', h, rfl, rfl⟩
  rcases h.proof_unfold with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨a, κ, κ', ha, rfl, rfl, hκ⟩ |
    ⟨a, κ, ha, rfl, hκ, -⟩
  · rw [bot_bind, bot_bind]
    exact Or.inl ⟨rfl, rfl⟩
  · rw [ret_bind, ret_bind]
    exact (hf x).proof_unfold.proof_mono fun _ _ h => Or.inr h
  · rw [bind_node, bind_node]
    exact Or.inr (Or.inr (Or.inl ⟨a, _, _, ha, rfl, rfl, fun b =>
      Or.inl ⟨κ b, κ' b, hκ b, rfl, rfl⟩⟩))
  · rw [bind_node]
    refine Or.inr (Or.inr (Or.inr ⟨a, _, ha, rfl, fun b => Or.inl ⟨κ b, c', hκ b, rfl, rfl⟩,
      fun hne b => ?_⟩))
    have hc' : c' ≠ ⊥ := fun e => hne (by rw [e, bot_bind])
    exact ObFin.proof_bind_of_erases (hκ b) hc' fun x e =>
      (hf x).proof_fin (by rw [← ret_bind x f', ← e]; exact hne)

section Dagger

variable {c c' : X → Tree R (Y ⊕ X)}

theorem Erases.proof_silent (hc : ∀ x, Erases Ob (c x) (c' x)) {x x' : X} (h : Silent c x x') :
    Silent c' x x' := by
  induction h with
  | refl x => exact .refl x
  | @step x x₁ x' e _ ih =>
    have h1 := hc x
    rw [e] at h1
    exact .step h1.proof_of_ret ih

theorem proof_dagger_ne_bot_of_erases (hc : ∀ x, Erases Ob (c x) (c' x)) {x : X}
    (h : dagger c' x ≠ ⊥) : dagger c x ≠ ⊥ := by
  obtain ⟨x', hs, hx', e⟩ := dagger_ne_bot h
  rw [e] at h
  clear e
  induction hs with
  | refl x =>
    rw [dagger_fix]
    rw [dagger_fix] at h
    rcases (hc x).proof_unfold with ⟨-, e⟩ | ⟨z, e, e'⟩ | ⟨a, κ, κ', -, e, -⟩ | ⟨a, κ, -, e, -⟩
    · rw [e, bot_bind] at h
      exact (h rfl).elim
    · cases z with
      | inl y =>
        rw [e, ret_bind]
        exact fun h0 => bot_ne_ret y h0.symm
      | inr x'' => exact (hx' x'' e').elim
    · rw [e, bind_node]
      exact fun h0 => bot_ne_node _ _ h0.symm
    · rw [e, bind_node]
      exact fun h0 => bot_ne_node _ _ h0.symm
  | @step x x₁ x' e₁ _ ih =>
    rcases (hc x).proof_unfold with ⟨-, e⟩ | ⟨z, e, e'⟩ | ⟨a, κ, κ', -, -, e, -⟩ | ⟨a, κ, -, e, -⟩
    · rw [e₁] at e
      exact (bot_ne_ret _ e.symm).elim
    · obtain rfl := ret_inj (e'.symm.trans e₁)
      rw [dagger_of_silent_step e]
      exact ih h hx'
    · rw [e₁] at e
      exact (ret_ne_node _ a κ' e).elim
    · rw [dagger_fix, e, bind_node]
      exact fun h0 => bot_ne_node _ _ h0.symm

theorem ObFin.proof_dagger_of_erases (hc : ∀ x, Erases Ob (c x) (c' x)) {x : X}
    (h : dagger c' x ≠ ⊥) : ObFin Ob (dagger c x) := by
  obtain ⟨x', hs, hx', e⟩ := dagger_ne_bot h
  rw [e] at h
  clear e
  induction hs with
  | refl x =>
    rw [dagger_fix]
    rw [dagger_fix] at h
    refine ObFin.proof_bind_of_erases (hc x) (fun e => h (by rw [e, bot_bind])) fun z e => ?_
    cases z with
    | inl y => exact .stop (not_isOb_ret y)
    | inr x'' => exact (hx' x'' e).elim
  | @step x x₁ x' e₁ _ ih =>
    rw [dagger_fix]
    refine ObFin.proof_bind_of_erases (hc x) (fun e => bot_ne_ret _ (e.symm.trans e₁)) fun z e => ?_
    obtain rfl := ret_inj (e.symm.trans e₁)
    exact ih h hx'

/-- The trees of the two loops after a part of a round. -/
private def LoopRel (Ob : Act → Prop) (c c' : X → Tree R (Y ⊕ X)) (e e' : Tree R Y) : Prop :=
  ∃ d d' : Tree R (Y ⊕ X), Erases Ob d d' ∧ e = d.bind (Sum.elim Tree.ret (dagger c)) ∧
    e' = d'.bind (Sum.elim Tree.ret (dagger c'))

private theorem erasesF_round (hc : ∀ x, Erases Ob (c x) (c' x)) {d d' : Tree R (Y ⊕ X)}
    (h : Erases Ob d d') (hd : ∀ x, d ≠ Tree.ret (Sum.inr x)) :
    ErasesF Ob (LoopRel Ob c c') (d.bind (Sum.elim Tree.ret (dagger c)))
      (d'.bind (Sum.elim Tree.ret (dagger c'))) := by
  rcases h.proof_unfold with ⟨rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨a, κ, κ', ha, rfl, rfl, hκ⟩ |
    ⟨a, κ, ha, rfl, hκ, -⟩
  · rw [bot_bind, bot_bind]
    exact Or.inl ⟨rfl, rfl⟩
  · cases z with
    | inl y =>
      rw [ret_bind, ret_bind]
      exact Or.inr (Or.inl ⟨y, rfl, rfl⟩)
    | inr x => exact (hd x rfl).elim
  · rw [bind_node, bind_node]
    exact Or.inr (Or.inr (Or.inl ⟨a, _, _, ha, rfl, rfl, fun b => ⟨κ b, κ' b, hκ b, rfl, rfl⟩⟩))
  · rw [bind_node]
    refine Or.inr (Or.inr (Or.inr ⟨a, _, ha, rfl, fun b => ⟨κ b, d', hκ b, rfl, rfl⟩,
      fun hne b => ?_⟩))
    refine ObFin.proof_bind_of_erases (hκ b) (fun e => hne (by rw [e, bot_bind])) fun z e => ?_
    cases z with
    | inl y => exact .stop (not_isOb_ret y)
    | inr x =>
      refine ObFin.proof_dagger_of_erases hc ?_
      rw [e, ret_bind] at hne
      exact hne

private theorem erasesF_dagger (hc : ∀ x, Erases Ob (c x) (c' x)) (x : X) :
    ErasesF Ob (LoopRel Ob c c') (dagger c x) (dagger c' x) := by
  by_cases h0 : dagger c x = ⊥
  · have h1 : dagger c' x = ⊥ := by
      by_contra h
      exact proof_dagger_ne_bot_of_erases hc h h0
    exact Or.inl ⟨h0, h1⟩
  · obtain ⟨x', hs, hx', e⟩ := dagger_ne_bot h0
    rw [e, dagger_of_silent (Erases.proof_silent hc hs), dagger_fix c x', dagger_fix c' x']
    exact erasesF_round hc (hc x') hx'

theorem Erases.proof_dagger (hc : ∀ x, Erases Ob (c x) (c' x)) (x : X) :
    Erases Ob (dagger c x) (dagger c' x) := by
  refine Erases.proof_coind (LoopRel Ob c c') ?_ ⟨c x, c' x, hc x, dagger_fix c x, dagger_fix c' x⟩
  rintro e e' ⟨d, d', h, rfl, rfl⟩
  refine ErasesF.proof_mono (fun _ _ h => Or.inl h) ?_
  by_cases hd : ∃ x, d = Tree.ret (Sum.inr x)
  · obtain ⟨x, rfl⟩ := hd
    obtain rfl := h.proof_of_ret
    rw [ret_bind, ret_bind]
    exact erasesF_dagger hc x
  · exact erasesF_round hc h fun x e => hd ⟨x, e⟩

end Dagger

end Tree

end SSA
