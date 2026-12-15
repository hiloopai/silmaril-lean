module

public import Silmaril.SSA.Krishnaswami.Par.ChSim.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChSim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Tree.Match

variable {Act : Type u} {R : Act → Type u} {X X' X'' : Type u}

theorem proof_mono {ρ ρ' : X → X' → Prop} {r r' : Tree R X → Tree R X' → Prop}
    (hρ : ∀ x x', ρ x x' → ρ' x x') (hr : ∀ t t', r t t' → r' t t') {t : Tree R X}
    {t' : Tree R X'} (h : Tree.Match ρ r t t') : Tree.Match ρ' r' t t' := by
  cases h with
  | ret h => exact .ret (hρ _ _ h)
  | bot => exact .bot
  | node a h => exact .node a fun b => hr _ _ (h b)

theorem proof_refl {r : Tree R X → Tree R X → Prop} (hr : ∀ t, r t t) (t : Tree R X) :
    Tree.Match Eq r t t := by
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact .bot
  · exact .ret rfl
  · exact .node a fun b => hr _

theorem proof_comp {ρ : X → X' → Prop} {σ : X' → X'' → Prop} {r : Tree R X → Tree R X' → Prop}
    {s : Tree R X' → Tree R X'' → Prop} {t : Tree R X} {t' : Tree R X'} {t'' : Tree R X''}
    (h : Tree.Match ρ r t t') (h' : Tree.Match σ s t' t'') :
    Tree.Match (fun x z => ∃ y, ρ x y ∧ σ y z) (fun u w => ∃ v, r u v ∧ s v w) t t'' := by
  cases h with
  | ret h =>
    generalize he : (Tree.ret _ : Tree R X') = u at h'
    cases h' with
    | ret h' => obtain rfl := Tree.ret_inj he; exact .ret ⟨_, h, h'⟩
    | bot => exact (Tree.bot_ne_ret _ he.symm).elim
    | node a _ => exact (Tree.ret_ne_node _ _ _ he).elim
  | bot =>
    generalize he : (⊥ : Tree R X') = u at h'
    cases h' with
    | ret h' => exact (Tree.bot_ne_ret _ he).elim
    | bot => exact .bot
    | node a _ => exact (Tree.bot_ne_node _ _ he).elim
  | node a h =>
    generalize he : (Tree.node a _ : Tree R X') = u at h'
    cases h' with
    | ret h' => exact (Tree.ret_ne_node _ _ _ he.symm).elim
    | bot => exact (Tree.bot_ne_node _ _ he.symm).elim
    | node a' h' =>
      obtain rfl := Tree.node_act_inj he
      obtain rfl := Tree.node_inj he
      exact .node a fun b => ⟨_, h b, h' b⟩

theorem proof_ret_left {ρ : X → X' → Prop} {r : Tree R X → Tree R X' → Prop} {x : X}
    {t' : Tree R X'} (h : Tree.Match ρ r (Tree.ret x) t') : ∃ x', t' = Tree.ret x' ∧ ρ x x' := by
  generalize he : (Tree.ret x : Tree R X) = u at h
  cases h with
  | ret h => obtain rfl := Tree.ret_inj he; exact ⟨_, rfl, h⟩
  | bot => exact (Tree.bot_ne_ret _ he.symm).elim
  | node a _ => exact (Tree.ret_ne_node _ _ _ he).elim

theorem proof_bot_left {ρ : X → X' → Prop} {r : Tree R X → Tree R X' → Prop}
    {t' : Tree R X'} (h : Tree.Match ρ r ⊥ t') : t' = ⊥ := by
  generalize he : (⊥ : Tree R X) = u at h
  cases h with
  | ret h => exact (Tree.bot_ne_ret _ he).elim
  | bot => rfl
  | node a _ => exact (Tree.bot_ne_node _ _ he).elim

theorem proof_node_left {ρ : X → X' → Prop} {r : Tree R X → Tree R X' → Prop} {a : Act}
    {κ : R a → Tree R X} {t' : Tree R X'} (h : Tree.Match ρ r (Tree.node a κ) t') :
    ∃ κ' : R a → Tree R X', t' = Tree.node a κ' ∧ ∀ b, r (κ b) (κ' b) := by
  generalize he : (Tree.node a κ : Tree R X) = u at h
  cases h with
  | ret h => exact (Tree.ret_ne_node _ _ _ he.symm).elim
  | bot => exact (Tree.bot_ne_node _ _ he.symm).elim
  | node a' h =>
    obtain rfl := Tree.node_act_inj he
    obtain rfl := Tree.node_inj he
    exact ⟨_, rfl, h⟩

end Tree.Match

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' X'' Y Y' : Type u}

namespace Sched

variable (𝒮 : M.Sched)

variable {𝒮}

theorem proof_chStep_l (κ : S.R 𝒮.ch → Tree S.R X) : 𝒮.ChStep (Tree.node 𝒮.ch κ) (κ 𝒮.l) :=
  ⟨κ, rfl, Or.inl rfl⟩

theorem proof_chStep_r (κ : S.R 𝒮.ch → Tree S.R X) : 𝒮.ChStep (Tree.node 𝒮.ch κ) (κ 𝒮.r) :=
  ⟨κ, rfl, Or.inr rfl⟩

theorem ChStep.proof_inv {κ : S.R 𝒮.ch → Tree S.R X} {t' : Tree S.R X}
    (h : 𝒮.ChStep (Tree.node 𝒮.ch κ) t') : t' = κ 𝒮.l ∨ t' = κ 𝒮.r := by
  obtain ⟨κ', e, h⟩ := h
  obtain rfl := Tree.node_inj e
  exact h

theorem ChStep.proof_not_noCh {t t' : Tree S.R X} (h : 𝒮.ChStep t t') : ¬ 𝒮.NoCh t := by
  obtain ⟨κ, rfl, -⟩ := h
  exact fun hn => hn κ rfl

theorem proof_noCh_ret (x : X) : 𝒮.NoCh (Tree.ret x : Tree S.R X) :=
  fun _ e => Tree.ret_ne_node _ _ _ e

theorem proof_noCh_bot : 𝒮.NoCh (⊥ : Tree S.R X) := fun _ e => Tree.bot_ne_node _ _ e

theorem proof_noCh_node {a : S.Act} (ha : a ≠ 𝒮.ch) (κ : S.R a → Tree S.R X) :
    𝒮.NoCh (Tree.node a κ) := fun _ e => ha (Tree.node_act_inj e)

theorem NoCh.proof_cases {t : Tree S.R X} (h : 𝒮.NoCh t) :
    t = ⊥ ∨ (∃ x, t = Tree.ret x) ∨
      ∃ (a : S.Act) (κ : S.R a → Tree S.R X), a ≠ 𝒮.ch ∧ t = Tree.node a κ := by
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨x, rfl⟩)
  · refine Or.inr (Or.inr ⟨a, κ, ?_, rfl⟩)
    rintro rfl
    exact h κ rfl

theorem Reach.proof_refl (t : Tree S.R X) : 𝒮.Reach t t := Relation.ReflTransGen.refl

theorem Reach.proof_trans {t t' t'' : Tree S.R X} (h : 𝒮.Reach t t') (h' : 𝒮.Reach t' t'') :
    𝒮.Reach t t'' := Relation.ReflTransGen.trans h h'

theorem ChStep.proof_reach {t t' : Tree S.R X} (h : 𝒮.ChStep t t') : 𝒮.Reach t t' :=
  Relation.ReflTransGen.single h

theorem Reach.proof_head {t t₁ t' : Tree S.R X} (h : 𝒮.ChStep t t₁) (h' : 𝒮.Reach t₁ t') :
    𝒮.Reach t t' := Relation.ReflTransGen.head h h'

theorem proof_reach_l (κ : S.R 𝒮.ch → Tree S.R X) : 𝒮.Reach (Tree.node 𝒮.ch κ) (κ 𝒮.l) :=
  (proof_chStep_l κ).proof_reach

theorem proof_reach_r (κ : S.R 𝒮.ch → Tree S.R X) : 𝒮.Reach (Tree.node 𝒮.ch κ) (κ 𝒮.r) :=
  (proof_chStep_r κ).proof_reach

theorem NoCh.proof_reach_eq {t t' : Tree S.R X} (hn : 𝒮.NoCh t) (h : 𝒮.Reach t t') : t' = t := by
  rcases Relation.ReflTransGen.cases_head h with e | ⟨t₁, hs, -⟩
  · exact e.symm
  · exact (hs.proof_not_noCh hn).elim

theorem Reach.proof_ret_eq {x : X} {t' : Tree S.R X} (h : 𝒮.Reach (Tree.ret x) t') :
    t' = Tree.ret x := (proof_noCh_ret x).proof_reach_eq h

theorem NoCh.proof_head {t : Tree S.R X} (h : 𝒮.NoCh t) : 𝒮.Head t t := ⟨Reach.proof_refl t, h⟩

theorem NoCh.proof_head_eq {t h : Tree S.R X} (hn : 𝒮.NoCh t) (hh : 𝒮.Head t h) : h = t :=
  hn.proof_reach_eq hh.1

theorem Head.proof_of_reach {t t₁ h : Tree S.R X} (hr : 𝒮.Reach t t₁) (hh : 𝒮.Head t₁ h) :
    𝒮.Head t h := ⟨hr.proof_trans hh.1, hh.2⟩

theorem proof_head_ret (x : X) : 𝒮.Head (Tree.ret x : Tree S.R X) (Tree.ret x) := (proof_noCh_ret x).proof_head

theorem Reach.proof_head_ret {t : Tree S.R X} {x : X} (h : 𝒮.Reach t (Tree.ret x)) :
    𝒮.Head t (Tree.ret x) := ⟨h, proof_noCh_ret x⟩

theorem ChStep.proof_bind {t t' : Tree S.R X} (h : 𝒮.ChStep t t') (k : X → Tree S.R Y) :
    𝒮.ChStep (t.bind k) (t'.bind k) := by
  obtain ⟨κ, rfl, h⟩ := h
  rw [Tree.bind_node]
  rcases h with rfl | rfl
  · exact proof_chStep_l _
  · exact proof_chStep_r _

theorem Reach.proof_bind {t t' : Tree S.R X} (h : 𝒮.Reach t t') (k : X → Tree S.R Y) :
    𝒮.Reach (t.bind k) (t'.bind k) := by
  induction h with
  | refl => exact Reach.proof_refl _
  | tail _ hs ih => exact ih.proof_trans (hs.proof_bind k).proof_reach

theorem ChStep.proof_of_bind {t : Tree S.R X} {k : X → Tree S.R Y} {T : Tree S.R Y}
    (h : 𝒮.ChStep (t.bind k) T) :
    (∃ t', 𝒮.ChStep t t' ∧ T = t'.bind k) ∨ ∃ x, t = Tree.ret x ∧ 𝒮.ChStep (k x) T := by
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.bot_bind] at h
    exact (h.proof_not_noCh proof_noCh_bot).elim
  · rw [Tree.ret_bind] at h
    exact Or.inr ⟨x, rfl, h⟩
  · rw [Tree.bind_node] at h
    obtain ⟨κ', e, h⟩ := h
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    left
    rcases h with rfl | rfl
    · exact ⟨_, proof_chStep_l κ, rfl⟩
    · exact ⟨_, proof_chStep_r κ, rfl⟩

theorem Reach.proof_of_bind {k : X → Tree S.R Y} {T₀ T : Tree S.R Y} (h : 𝒮.Reach T₀ T) :
    ∀ t : Tree S.R X, T₀ = t.bind k →
      (∃ t', 𝒮.Reach t t' ∧ T = t'.bind k) ∨ ∃ x, 𝒮.Reach t (Tree.ret x) ∧ 𝒮.Reach (k x) T := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun t e => Or.inl ⟨t, Reach.proof_refl t, e⟩
  | head hs hr ih =>
    rintro t rfl
    rcases hs.proof_of_bind with ⟨t', hs', rfl⟩ | ⟨x, rfl, hs'⟩
    · rcases ih t' rfl with ⟨t'', hr', e⟩ | ⟨x, hr', hk⟩
      · exact Or.inl ⟨t'', Reach.proof_head hs' hr', e⟩
      · exact Or.inr ⟨x, Reach.proof_head hs' hr', hk⟩
    · exact Or.inr ⟨x, Reach.proof_refl _, Reach.proof_head hs' hr⟩

theorem NoCh.proof_of_bind {t : Tree S.R X} {k : X → Tree S.R Y} (h : 𝒮.NoCh (t.bind k)) :
    𝒮.NoCh t := by
  rintro κ rfl
  rw [Tree.bind_node] at h
  exact h _ rfl

theorem NoCh.proof_bind {t : Tree S.R X} (h : 𝒮.NoCh t) (hn : ∀ x, t ≠ Tree.ret x)
    (k : X → Tree S.R Y) : 𝒮.NoCh (t.bind k) := by
  rcases h.proof_cases with rfl | ⟨x, rfl⟩ | ⟨a, κ, ha, rfl⟩
  · rw [Tree.bot_bind]
    exact proof_noCh_bot
  · exact (hn x rfl).elim
  · rw [Tree.bind_node]
    exact proof_noCh_node ha _

theorem Head.proof_of_bind {t : Tree S.R X} {k : X → Tree S.R Y} {h : Tree S.R Y}
    (hh : 𝒮.Head (t.bind k) h) :
    (∃ x, 𝒮.Head t (Tree.ret x) ∧ 𝒮.Head (k x) h) ∨
      ∃ h₀, 𝒮.Head t h₀ ∧ (∀ x, h₀ ≠ Tree.ret x) ∧ h = h₀.bind k := by
  rcases hh.1.proof_of_bind t rfl with ⟨t', hr, rfl⟩ | ⟨x, hr, hk⟩
  · by_cases hx : ∃ x, t' = Tree.ret x
    · obtain ⟨x, rfl⟩ := hx
      refine Or.inl ⟨x, hr.proof_head_ret, ?_⟩
      have := hh.2
      rw [Tree.ret_bind] at this ⊢
      exact this.proof_head
    · exact Or.inr ⟨t', ⟨hr, hh.2.proof_of_bind⟩, fun x e => hx ⟨x, e⟩, rfl⟩
  · exact Or.inl ⟨x, hr.proof_head_ret, hk, hh.2⟩

theorem Head.proof_bind_ret {t : Tree S.R X} {k : X → Tree S.R Y} {x : X} {h : Tree S.R Y}
    (ht : 𝒮.Head t (Tree.ret x)) (hk : 𝒮.Head (k x) h) : 𝒮.Head (t.bind k) h := by
  refine ⟨(ht.1.proof_bind k).proof_trans ?_, hk.2⟩
  rw [Tree.ret_bind]
  exact hk.1

theorem Head.proof_bind {t h₀ : Tree S.R X} (ht : 𝒮.Head t h₀) (hn : ∀ x, h₀ ≠ Tree.ret x)
    (k : X → Tree S.R Y) : 𝒮.Head (t.bind k) (h₀.bind k) :=
  ⟨ht.1.proof_bind k, ht.2.proof_bind hn k⟩

variable (𝒮)

variable {𝒮} {ρ : X → X' → Prop}

theorem LeF.proof_mono {ρ' : X → X' → Prop} {r r' : Tree S.R X → Tree S.R X' → Prop}
    (hρ : ∀ x x', ρ x x' → ρ' x x') (hr : ∀ t t', r t t' → r' t t') {t : Tree S.R X}
    {t' : Tree S.R X'} (h : 𝒮.LeF ρ r t t') : 𝒮.LeF ρ' r' t t' :=
  ⟨fun x e => (h.1 x e).imp fun _ hx => ⟨hx.1, hρ _ _ hx.2⟩, h.2.1, fun h₀ hh =>
    (h.2.2 h₀ hh).imp fun _ hm => ⟨hm.1, hm.2.proof_mono hρ hr⟩⟩

theorem LeF.proof_of_reach_left {r : Tree S.R X → Tree S.R X' → Prop} {t t₀ : Tree S.R X}
    {t' : Tree S.R X'} (h : 𝒮.LeF ρ r t t') (hr : 𝒮.Reach t t₀) (hn : ∀ x, t₀ ≠ Tree.ret x) :
    𝒮.LeF ρ r t₀ t' :=
  ⟨fun x e => (hn x e).elim, fun x' e => by
    obtain ⟨x, rfl⟩ := h.2.1 x' e
    exact ⟨x, hr.proof_ret_eq⟩, fun h₀ hh => h.2.2 h₀ (hh.proof_of_reach hr)⟩

theorem Le.proof_unfold {t : Tree S.R X} {t' : Tree S.R X'} (h : 𝒮.Le ρ t t') :
    𝒮.LeF ρ (𝒮.Le ρ) t t' := by
  obtain ⟨r, hr, hstep⟩ := h
  exact (hstep t t' hr).proof_mono (fun _ _ h => h) fun u u' hu => ⟨r, hu, hstep⟩

theorem Le.proof_coind (r : Tree S.R X → Tree S.R X' → Prop) {t : Tree S.R X} {t' : Tree S.R X'}
    (h : r t t')
    (hstep : ∀ t t', r t t' → 𝒮.LeF ρ (fun u u' => r u u' ∨ 𝒮.Le ρ u u' ∨
      ∃ u₀, 𝒮.Reach u₀ u ∧ (∀ x, u ≠ Tree.ret x) ∧ r u₀ u') t t') : 𝒮.Le ρ t t' := by
  refine ⟨fun u u' => r u u' ∨ 𝒮.Le ρ u u' ∨
    ∃ u₀, 𝒮.Reach u₀ u ∧ (∀ x, u ≠ Tree.ret x) ∧ r u₀ u', Or.inl h, ?_⟩
  rintro u u' (hu | hu | ⟨u₀, hr, hn, hu⟩)
  · exact hstep u u' hu
  · exact hu.proof_unfold.proof_mono (fun _ _ h => h) fun _ _ h => Or.inr (Or.inl h)
  · exact (hstep u₀ u' hu).proof_of_reach_left hr hn

theorem Le.proof_ret {x : X} {x' : X'} (h : ρ x x') :
    𝒮.Le ρ (Tree.ret x : Tree S.R X) (Tree.ret x') := by
  refine ⟨fun u u' => u = Tree.ret x ∧ u' = Tree.ret x', ⟨rfl, rfl⟩, ?_⟩
  rintro u u' ⟨rfl, rfl⟩
  refine ⟨fun y e => ⟨x', rfl, Tree.ret_inj e ▸ h⟩, fun _ _ => ⟨x, rfl⟩, fun h₀ hh => ?_⟩
  obtain rfl := (proof_noCh_ret x).proof_head_eq hh
  exact ⟨_, proof_head_ret x', .ret h⟩

theorem Le.proof_ret_inv {x : X} {t' : Tree S.R X'} (h : 𝒮.Le ρ (Tree.ret x) t') :
    ∃ x', t' = Tree.ret x' ∧ ρ x x' := h.proof_unfold.1 x rfl

theorem Le.proof_ret_inv_right {t : Tree S.R X} {x' : X'} (h : 𝒮.Le ρ t (Tree.ret x')) :
    ∃ x, t = Tree.ret x := h.proof_unfold.2.1 x' rfl

theorem Le.proof_bot : 𝒮.Le ρ (⊥ : Tree S.R X) (⊥ : Tree S.R X') := by
  refine ⟨fun u u' => u = ⊥ ∧ u' = ⊥, ⟨rfl, rfl⟩, ?_⟩
  rintro u u' ⟨rfl, rfl⟩
  refine ⟨fun y e => (Tree.bot_ne_ret _ e).elim, fun y e => (Tree.bot_ne_ret _ e).elim,
    fun h₀ hh => ?_⟩
  obtain rfl := proof_noCh_bot.proof_head_eq hh
  exact ⟨_, proof_noCh_bot.proof_head, .bot⟩

theorem Le.proof_node (a : S.Act) {κ : S.R a → Tree S.R X} {κ' : S.R a → Tree S.R X'}
    (h : ∀ b, 𝒮.Le ρ (κ b) (κ' b)) : 𝒮.Le ρ (Tree.node a κ) (Tree.node a κ') := by
  refine Le.proof_coind (fun u u' => u = Tree.node a κ ∧ u' = Tree.node a κ') ⟨rfl, rfl⟩ ?_
  rintro u u' ⟨rfl, rfl⟩
  refine ⟨fun y e => (Tree.ret_ne_node _ _ _ e.symm).elim,
    fun y e => (Tree.ret_ne_node _ _ _ e.symm).elim, fun h₀ hh => ?_⟩
  by_cases ha : a = 𝒮.ch
  · subst ha
    rcases Relation.ReflTransGen.cases_head hh.1 with e | ⟨t₁, hs, hr⟩
    · exact (hh.2 κ e.symm).elim
    · rcases hs.proof_inv with rfl | rfl
      · obtain ⟨h', hh', hm⟩ := (h 𝒮.l).proof_unfold.2.2 h₀ ⟨hr, hh.2⟩
        exact ⟨h', hh'.proof_of_reach (proof_reach_l κ'), hm.proof_mono (fun _ _ h => h) fun _ _ h => Or.inr (Or.inl h)⟩
      · obtain ⟨h', hh', hm⟩ := (h 𝒮.r).proof_unfold.2.2 h₀ ⟨hr, hh.2⟩
        exact ⟨h', hh'.proof_of_reach (proof_reach_r κ'), hm.proof_mono (fun _ _ h => h) fun _ _ h => Or.inr (Or.inl h)⟩
  · obtain rfl := (proof_noCh_node ha κ).proof_head_eq hh
    exact ⟨_, (proof_noCh_node ha κ').proof_head, .node a fun b => Or.inr (Or.inl (h b))⟩

theorem Le.proof_refl (t : Tree S.R X) : 𝒮.Le Eq t t :=
  ⟨Eq, rfl, by
    rintro u _ rfl
    exact ⟨fun x e => ⟨x, e, rfl⟩, fun x e => ⟨x, e⟩,
      fun h hh => ⟨h, hh, Tree.Match.proof_refl (fun _ => rfl) h⟩⟩⟩

theorem Le.proof_trans {σ : X' → X'' → Prop} {t : Tree S.R X} {t' : Tree S.R X'} {t'' : Tree S.R X''}
    (h : 𝒮.Le ρ t t') (h' : 𝒮.Le σ t' t'') : 𝒮.Le (fun x z => ∃ y, ρ x y ∧ σ y z) t t'' := by
  refine ⟨fun u w => ∃ v, 𝒮.Le ρ u v ∧ 𝒮.Le σ v w, ⟨t', h, h'⟩, ?_⟩
  rintro u w ⟨v, h, h'⟩
  refine ⟨fun x e => ?_, fun z e => ?_, fun h₀ hh => ?_⟩
  · obtain ⟨y, rfl, hy⟩ := h.proof_unfold.1 x e
    obtain ⟨z, rfl, hz⟩ := h'.proof_unfold.1 y rfl
    exact ⟨z, rfl, y, hy, hz⟩
  · obtain ⟨y, rfl⟩ := h'.proof_unfold.2.1 z e
    exact h.proof_unfold.2.1 y rfl
  · obtain ⟨h₁, hh₁, hm₁⟩ := h.proof_unfold.2.2 h₀ hh
    obtain ⟨h₂, hh₂, hm₂⟩ := h'.proof_unfold.2.2 h₁ hh₁
    exact ⟨h₂, hh₂, hm₁.proof_comp hm₂⟩

theorem Le.proof_of_reach_left {t t₀ : Tree S.R X} {t' : Tree S.R X'} (h : 𝒮.Le ρ t t')
    (hr : 𝒮.Reach t t₀) (hn : ∀ x, t₀ ≠ Tree.ret x) : 𝒮.Le ρ t₀ t' :=
  ⟨fun u u' => 𝒮.Le ρ u u' ∨ (u = t₀ ∧ u' = t'), Or.inr ⟨rfl, rfl⟩, by
    rintro u u' (hu | ⟨rfl, rfl⟩)
    · exact hu.proof_unfold.proof_mono (fun _ _ h => h) fun _ _ h => Or.inl h
    · exact (h.proof_unfold.proof_of_reach_left hr hn).proof_mono (fun _ _ h => h) fun _ _ h => Or.inl h⟩

theorem Le.proof_reach_left {t t₀ : Tree S.R X} {t' : Tree S.R X'} (h : 𝒮.Le ρ t t')
    (hr : 𝒮.Reach t t₀) : ∃ t₀', 𝒮.Reach t' t₀' ∧ 𝒮.Le ρ t₀ t₀' := by
  by_cases hx : ∃ x, t₀ = Tree.ret x
  · obtain ⟨x, rfl⟩ := hx
    obtain ⟨h', hh', hm⟩ := h.proof_unfold.2.2 _ hr.proof_head_ret
    obtain ⟨x', rfl, hx'⟩ := hm.proof_ret_left
    exact ⟨_, hh'.1, Le.proof_ret hx'⟩
  · exact ⟨t', Reach.proof_refl t', h.proof_of_reach_left hr fun x e => hx ⟨x, e⟩⟩

theorem Le.proof_head {t h : Tree S.R X} {t' : Tree S.R X'} (hle : 𝒮.Le ρ t t') (hh : 𝒮.Head t h) :
    ∃ h', 𝒮.Head t' h' ∧ Tree.Match ρ (𝒮.Le ρ) h h' := hle.proof_unfold.2.2 h hh

theorem Le.proof_bind {σ : Y → Y' → Prop} {t : Tree S.R X} {t' : Tree S.R X'} {k : X → Tree S.R Y}
    {k' : X' → Tree S.R Y'} (h : 𝒮.Le ρ t t') (hk : ∀ x x', ρ x x' → 𝒮.Le σ (k x) (k' x')) :
    𝒮.Le σ (t.bind k) (t'.bind k') := by
  refine Le.proof_coind (fun u u' => ∃ t t', 𝒮.Le ρ t t' ∧ u = t.bind k ∧ u' = t'.bind k')
    ⟨t, t', h, rfl, rfl⟩ ?_
  rintro u u' ⟨t, t', h, rfl, rfl⟩
  refine ⟨fun y e => ?_, fun y' e => ?_, fun h₀ hh => ?_⟩
  · rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at e
      exact (Tree.bot_ne_ret _ e).elim
    · obtain ⟨x', rfl, hx⟩ := h.proof_ret_inv
      rw [Tree.ret_bind] at e ⊢
      exact (hk x x' hx).proof_unfold.1 y e
    · rw [Tree.bind_node] at e
      exact (Tree.ret_ne_node _ _ _ e.symm).elim
  · rcases Tree.cases t' with rfl | ⟨x', rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at e
      exact (Tree.bot_ne_ret _ e).elim
    · obtain ⟨x, rfl⟩ := h.proof_ret_inv_right
      obtain ⟨x'', e', hx⟩ := h.proof_ret_inv
      obtain rfl := Tree.ret_inj e'
      rw [Tree.ret_bind] at e ⊢
      exact (hk x x' hx).proof_unfold.2.1 y' e
    · rw [Tree.bind_node] at e
      exact (Tree.ret_ne_node _ _ _ e.symm).elim
  · rcases hh.proof_of_bind with ⟨x, hx, hkx⟩ | ⟨h₁, hh₁, hn, rfl⟩
    · obtain ⟨h', hh', hm⟩ := h.proof_head hx
      obtain ⟨x', rfl, hx'⟩ := hm.proof_ret_left
      obtain ⟨h'', hh'', hm'⟩ := (hk x x' hx').proof_head hkx
      exact ⟨h'', hh'.proof_bind_ret hh'', hm'.proof_mono (fun _ _ h => h) fun _ _ h => Or.inr (Or.inl h)⟩
    · obtain ⟨h', hh', hm⟩ := h.proof_head hh₁
      rcases hh₁.2.proof_cases with rfl | ⟨x, rfl⟩ | ⟨a, κ, ha, rfl⟩
      · obtain rfl := hm.proof_bot_left
        refine ⟨_, hh'.proof_bind (fun x e => Tree.bot_ne_ret _ e) k', ?_⟩
        rw [Tree.bot_bind, Tree.bot_bind]
        exact .bot
      · exact (hn x rfl).elim
      · obtain ⟨κ', rfl, hκ⟩ := hm.proof_node_left
        refine ⟨_, hh'.proof_bind (fun x e => Tree.ret_ne_node _ _ _ e.symm) k', ?_⟩
        rw [Tree.bind_node, Tree.bind_node]
        exact .node a fun b => Or.inl ⟨κ b, κ' b, hκ b, rfl, rfl⟩

end Sched

end Machine

end SSA
