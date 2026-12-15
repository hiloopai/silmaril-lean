module

public import Silmaril.SSA.Krishnaswami.Par.ChInter.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChInter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' Z Z' : Type u}

namespace Sched

variable {𝒮 : M.Sched}

theorem proof_inter_eq_ret {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {p : X × Y}
    (h : 𝒮.inter c₁ c₂ = Tree.ret p) : c₁ = Tree.ret p.1 ∧ c₂ = Tree.ret p.2 := by
  rcases 𝒮.inter_cases c₁ c₂ with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨-, -, e⟩
  · rw [inter_ret_left] at h
    rcases Tree.cases c₂ with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at h
      exact (Tree.bot_ne_ret _ h).elim
    · rw [Tree.ret_bind] at h
      obtain rfl := Tree.ret_inj h
      exact ⟨rfl, rfl⟩
    · rw [Tree.bind_node] at h
      exact (Tree.ret_ne_node _ _ _ h.symm).elim
  · rw [inter_ret_right] at h
    rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at h
      exact (Tree.bot_ne_ret _ h).elim
    · rw [Tree.ret_bind] at h
      obtain rfl := Tree.ret_inj h
      exact ⟨rfl, rfl⟩
    · rw [Tree.bind_node] at h
      exact (Tree.ret_ne_node _ _ _ h.symm).elim
  · rw [e] at h
    exact (Tree.ret_ne_node _ _ _ h.symm).elim

theorem proof_inter_ret_ret (x : X) (y : Y) :
    𝒮.inter (Tree.ret x : Tree S.R X) (Tree.ret y : Tree S.R Y) = Tree.ret (x, y) := by
  rw [inter_ret_left, Tree.ret_bind]

theorem proof_interL_ne_ret {c₁ : Tree S.R X} (h₁ : ∀ x, c₁ ≠ Tree.ret x) (c₂ : Tree S.R Y)
    (p : X × Y) : 𝒮.interL c₁ c₂ ≠ Tree.ret p := by
  intro e
  obtain ⟨x, -, rfl, -⟩ := Tree.side_eq_ret e
  exact h₁ x rfl

theorem proof_interR_ne_ret (c₁ : Tree S.R X) {c₂ : Tree S.R Y} (h₂ : ∀ y, c₂ ≠ Tree.ret y)
    (p : X × Y) : 𝒮.interR c₁ c₂ ≠ Tree.ret p := by
  intro e
  obtain ⟨y, -, rfl, -⟩ := Tree.side_eq_ret e
  exact h₂ y rfl

theorem proof_interL_bot (c₂ : Tree S.R Y) : 𝒮.interL (⊥ : Tree S.R X) c₂ = ⊥ := Tree.side_bot _ _ _

theorem proof_interR_bot (c₁ : Tree S.R X) : 𝒮.interR c₁ (⊥ : Tree S.R Y) = ⊥ := Tree.side_bot _ _ _

theorem ChStep.proof_of_inter {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {T T' : Tree S.R (X × Y)}
    (hf : 𝒮.IForm c₁ c₂ T) (hs : 𝒮.ChStep T T') :
    ∃ d₁ d₂, 𝒮.Reach c₁ d₁ ∧ 𝒮.Reach c₂ d₂ ∧ 𝒮.IForm d₁ d₂ T' := by
  rcases hf with rfl | ⟨h₁, h₂, rfl | rfl⟩
  · rcases 𝒮.inter_cases c₁ c₂ with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨h₁, h₂, e⟩
    · rw [inter_ret_left] at hs
      rcases hs.of_bind with ⟨t', hs', rfl⟩ | ⟨y, -, hs'⟩
      · exact ⟨_, t', Reach.refl _, hs'.reach, Or.inl (𝒮.inter_ret_left x t').symm⟩
      · exact (hs'.not_noCh (noCh_ret _)).elim
    · rw [inter_ret_right] at hs
      rcases hs.of_bind with ⟨t', hs', rfl⟩ | ⟨x, -, hs'⟩
      · exact ⟨t', _, hs'.reach, Reach.refl _, Or.inl (𝒮.inter_ret_right t' y).symm⟩
      · exact (hs'.not_noCh (noCh_ret _)).elim
    · rw [e] at hs
      rcases hs.inv with rfl | rfl
      · exact ⟨c₁, c₂, Reach.refl _, Reach.refl _, Or.inr ⟨h₁, h₂, Or.inl (ite_eq_left rfl)⟩⟩
      · exact ⟨c₁, c₂, Reach.refl _, Reach.refl _,
          Or.inr ⟨h₁, h₂, Or.inr (ite_eq_right fun e => 𝒮.ne e.symm)⟩⟩
  · rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [proof_interL_bot] at hs
      exact (hs.not_noCh noCh_bot).elim
    · exact (h₁ x rfl).elim
    · rw [interL_node] at hs
      obtain ⟨κ', e, hs⟩ := hs
      obtain rfl := Tree.node_act_inj e
      obtain rfl := Tree.node_inj e
      rcases hs with rfl | rfl
      · exact ⟨κ 𝒮.l, c₂, reach_l κ, Reach.refl _, Or.inl rfl⟩
      · exact ⟨κ 𝒮.r, c₂, reach_r κ, Reach.refl _, Or.inl rfl⟩
  · rcases Tree.cases c₂ with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [proof_interR_bot] at hs
      exact (hs.not_noCh noCh_bot).elim
    · exact (h₂ y rfl).elim
    · rw [interR_node] at hs
      obtain ⟨κ', e, hs⟩ := hs
      obtain rfl := Tree.node_act_inj e
      obtain rfl := Tree.node_inj e
      rcases hs with rfl | rfl
      · exact ⟨c₁, κ 𝒮.l, Reach.refl _, reach_l κ, Or.inl rfl⟩
      · exact ⟨c₁, κ 𝒮.r, Reach.refl _, reach_r κ, Or.inl rfl⟩

theorem Reach.proof_of_iform {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {T T' : Tree S.R (X × Y)}
    (hr : 𝒮.Reach T T') (hf : 𝒮.IForm c₁ c₂ T) :
    ∃ d₁ d₂, 𝒮.Reach c₁ d₁ ∧ 𝒮.Reach c₂ d₂ ∧ 𝒮.IForm d₁ d₂ T' := by
  induction hr with
  | refl => exact ⟨c₁, c₂, Reach.refl _, Reach.refl _, hf⟩
  | tail _ hs ih =>
    obtain ⟨d₁, d₂, hr₁, hr₂, hf'⟩ := ih
    obtain ⟨e₁, e₂, hr₁', hr₂', hf''⟩ := hs.proof_of_inter hf'
    exact ⟨e₁, e₂, hr₁.trans hr₁', hr₂.trans hr₂', hf''⟩

theorem Reach.proof_of_inter {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {T' : Tree S.R (X × Y)}
    (hr : 𝒮.Reach (𝒮.inter c₁ c₂) T') :
    ∃ d₁ d₂, 𝒮.Reach c₁ d₁ ∧ 𝒮.Reach c₂ d₂ ∧ 𝒮.IForm d₁ d₂ T' := hr.proof_of_iform (Or.inl rfl)

theorem ChStep.proof_inter_left {c₁ c₁' : Tree S.R X} (hs : 𝒮.ChStep c₁ c₁') (c₂ : Tree S.R Y) :
    𝒮.Reach (𝒮.inter c₁ c₂) (𝒮.inter c₁' c₂) := by
  by_cases hy : ∃ y, c₂ = Tree.ret y
  · obtain ⟨y, rfl⟩ := hy
    rw [inter_ret_right, inter_ret_right]
    exact (hs.bind _).reach
  · have h₁ := hs.ne_ret
    obtain ⟨κ, rfl, hs⟩ := hs
    rw [𝒮.inter_eq h₁ fun y e => hy ⟨y, e⟩]
    refine Reach.head (chStep_l _) ?_
    rw [ite_eq_left rfl, interL_node]
    rcases hs with rfl | rfl
    · exact reach_l _
    · exact reach_r _

theorem ChStep.proof_inter_right (c₁ : Tree S.R X) {c₂ c₂' : Tree S.R Y} (hs : 𝒮.ChStep c₂ c₂') :
    𝒮.Reach (𝒮.inter c₁ c₂) (𝒮.inter c₁ c₂') := by
  by_cases hx : ∃ x, c₁ = Tree.ret x
  · obtain ⟨x, rfl⟩ := hx
    rw [inter_ret_left, inter_ret_left]
    exact (hs.bind _).reach
  · have h₂ := hs.ne_ret
    obtain ⟨κ, rfl, hs⟩ := hs
    rw [𝒮.inter_eq (fun x e => hx ⟨x, e⟩) h₂]
    refine Reach.head (chStep_r _) ?_
    rw [ite_eq_right fun e => 𝒮.ne e.symm, interR_node]
    rcases hs with rfl | rfl
    · exact reach_l _
    · exact reach_r _

theorem Reach.proof_inter {c₁ d₁ : Tree S.R X} {c₂ d₂ : Tree S.R Y} (h₁ : 𝒮.Reach c₁ d₁)
    (h₂ : 𝒮.Reach c₂ d₂) : 𝒮.Reach (𝒮.inter c₁ c₂) (𝒮.inter d₁ d₂) := by
  have hl : 𝒮.Reach (𝒮.inter c₁ c₂) (𝒮.inter d₁ c₂) := by
    induction h₁ with
    | refl => exact Reach.refl _
    | tail _ hs ih => exact ih.trans (hs.proof_inter_left c₂)
  refine hl.trans ?_
  induction h₂ with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact ih.trans (hs.proof_inter_right d₁)

theorem proof_reach_interL {c₁ : Tree S.R X} {c₂ : Tree S.R Y} (h₁ : ∀ x, c₁ ≠ Tree.ret x)
    (h₂ : ∀ y, c₂ ≠ Tree.ret y) : 𝒮.Reach (𝒮.inter c₁ c₂) (𝒮.interL c₁ c₂) := by
  rw [𝒮.inter_eq h₁ h₂]
  refine Reach.head (chStep_l _) ?_
  rw [ite_eq_left rfl]
  exact Reach.refl _

theorem proof_reach_interR {c₁ : Tree S.R X} {c₂ : Tree S.R Y} (h₁ : ∀ x, c₁ ≠ Tree.ret x)
    (h₂ : ∀ y, c₂ ≠ Tree.ret y) : 𝒮.Reach (𝒮.inter c₁ c₂) (𝒮.interR c₁ c₂) := by
  rw [𝒮.inter_eq h₁ h₂]
  refine Reach.head (chStep_r _) ?_
  rw [ite_eq_right fun e => 𝒮.ne e.symm]
  exact Reach.refl _

theorem IForm.proof_reach {d₁ : Tree S.R X} {d₂ : Tree S.R Y} {T : Tree S.R (X × Y)}
    (hf : 𝒮.IForm d₁ d₂ T) : 𝒮.Reach (𝒮.inter d₁ d₂) T := by
  rcases hf with rfl | ⟨h₁, h₂, rfl | rfl⟩
  · exact Reach.refl _
  · exact proof_reach_interL h₁ h₂
  · exact proof_reach_interR h₁ h₂

theorem NoCh.proof_act_ne {a : S.Act} {κ : S.R a → Tree S.R X} (h : 𝒮.NoCh (Tree.node a κ)) :
    a ≠ 𝒮.ch := by
  rintro rfl
  exact h κ rfl

theorem proof_head_inter_left {c₁ : Tree S.R X} {c₂ d₂ : Tree S.R Y} {a : S.Act}
    {κ : S.R a → Tree S.R X} (h₁ : 𝒮.Head c₁ (Tree.node a κ)) (h₂ : 𝒮.Reach c₂ d₂) :
    𝒮.Head (𝒮.inter c₁ c₂) (Tree.node a fun b => 𝒮.inter (κ b) d₂) := by
  refine ⟨(h₁.1.proof_inter h₂).trans ?_, noCh_node h₁.2.proof_act_ne _⟩
  by_cases hy : ∃ y, d₂ = Tree.ret y
  · obtain ⟨y, rfl⟩ := hy
    rw [inter_ret_right, Tree.bind_node]
    have : (fun b => 𝒮.inter (κ b) (Tree.ret y : Tree S.R Y)) =
        fun b => (κ b).bind fun x => Tree.ret (x, y) := funext fun b => inter_ret_right _ _ _
    rw [this]
    exact Reach.refl _
  · have := proof_reach_interL (𝒮 := 𝒮) (c₁ := Tree.node a κ) (c₂ := d₂)
      (fun x e => Tree.ret_ne_node _ _ _ e.symm) fun y e => hy ⟨y, e⟩
    rwa [interL_node] at this

theorem proof_head_inter_right {c₁ d₁ : Tree S.R X} {c₂ : Tree S.R Y} {a : S.Act}
    {κ : S.R a → Tree S.R Y} (h₁ : 𝒮.Reach c₁ d₁) (h₂ : 𝒮.Head c₂ (Tree.node a κ)) :
    𝒮.Head (𝒮.inter c₁ c₂) (Tree.node a fun b => 𝒮.inter d₁ (κ b)) := by
  refine ⟨(h₁.proof_inter h₂.1).trans ?_, noCh_node h₂.2.proof_act_ne _⟩
  by_cases hx : ∃ x, d₁ = Tree.ret x
  · obtain ⟨x, rfl⟩ := hx
    rw [inter_ret_left, Tree.bind_node]
    have : (fun b => 𝒮.inter (Tree.ret x : Tree S.R X) (κ b)) =
        fun b => (κ b).bind fun y => Tree.ret (x, y) := funext fun b => inter_ret_left _ _ _
    rw [this]
    exact Reach.refl _
  · have := proof_reach_interR (𝒮 := 𝒮) (c₁ := d₁) (c₂ := Tree.node a κ)
      (fun x e => hx ⟨x, e⟩) fun y e => Tree.ret_ne_node _ _ _ e.symm
    rwa [interR_node] at this

theorem proof_head_inter_bot_left {c₁ : Tree S.R X} (h₁ : 𝒮.Reach c₁ ⊥) (c₂ : Tree S.R Y) :
    𝒮.Head (𝒮.inter c₁ c₂) ⊥ := by
  refine ⟨(h₁.proof_inter (Reach.refl c₂)).trans ?_, noCh_bot⟩
  by_cases hy : ∃ y, c₂ = Tree.ret y
  · obtain ⟨y, rfl⟩ := hy
    rw [inter_ret_right, Tree.bot_bind]
    exact Reach.refl _
  · have := proof_reach_interL (𝒮 := 𝒮) (c₁ := (⊥ : Tree S.R X)) (c₂ := c₂)
      (fun x e => Tree.bot_ne_ret _ e) fun y e => hy ⟨y, e⟩
    rwa [proof_interL_bot] at this

theorem proof_head_inter_bot_right (c₁ : Tree S.R X) {c₂ : Tree S.R Y} (h₂ : 𝒮.Reach c₂ ⊥) :
    𝒮.Head (𝒮.inter c₁ c₂) ⊥ := by
  refine ⟨((Reach.refl c₁).proof_inter h₂).trans ?_, noCh_bot⟩
  by_cases hx : ∃ x, c₁ = Tree.ret x
  · obtain ⟨x, rfl⟩ := hx
    rw [inter_ret_left, Tree.bot_bind]
    exact Reach.refl _
  · have := proof_reach_interR (𝒮 := 𝒮) (c₁ := c₁) (c₂ := (⊥ : Tree S.R Y))
      (fun x e => hx ⟨x, e⟩) fun y e => Tree.bot_ne_ret _ e
    rwa [proof_interR_bot] at this

theorem proof_head_inter_ret {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {x : X} {y : Y}
    (h₁ : 𝒮.Reach c₁ (Tree.ret x)) (h₂ : 𝒮.Reach c₂ (Tree.ret y)) :
    𝒮.Head (𝒮.inter c₁ c₂) (Tree.ret (x, y)) := by
  have := h₁.proof_inter h₂
  rw [proof_inter_ret_ret] at this
  exact this.head_ret

theorem Head.proof_of_inter {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {h : Tree S.R (X × Y)}
    (hh : 𝒮.Head (𝒮.inter c₁ c₂) h) :
    (∃ (a : S.Act) (κ : S.R a → Tree S.R X) (d₂ : Tree S.R Y), 𝒮.Head c₁ (Tree.node a κ) ∧
        𝒮.Reach c₂ d₂ ∧ h = Tree.node a fun b => 𝒮.inter (κ b) d₂) ∨
      (∃ (a : S.Act) (κ : S.R a → Tree S.R Y) (d₁ : Tree S.R X), 𝒮.Reach c₁ d₁ ∧
        𝒮.Head c₂ (Tree.node a κ) ∧ h = Tree.node a fun b => 𝒮.inter d₁ (κ b)) ∨
      (h = ⊥ ∧ (𝒮.Reach c₁ ⊥ ∨ 𝒮.Reach c₂ ⊥)) ∨
      ∃ x y, 𝒮.Reach c₁ (Tree.ret x) ∧ 𝒮.Reach c₂ (Tree.ret y) ∧ h = Tree.ret (x, y) := by
  obtain ⟨d₁, d₂, hr₁, hr₂, hf⟩ := hh.1.proof_of_inter
  have hn := hh.2
  rcases hf with rfl | ⟨h₁, h₂, rfl | rfl⟩
  · rcases 𝒮.inter_cases d₁ d₂ with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨-, -, e⟩
    · rw [inter_ret_left] at hn ⊢
      rcases hn.of_bind.cases with rfl | ⟨y, rfl⟩ | ⟨a, κ, ha, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨Tree.bot_bind _, Or.inr hr₂⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, y, hr₁, hr₂, Tree.ret_bind _ _⟩))
      · refine Or.inr (Or.inl ⟨a, κ, _, hr₁, ⟨hr₂, noCh_node ha κ⟩, ?_⟩)
        rw [Tree.bind_node]
        congr 1
        funext b
        rw [inter_ret_left]
    · rw [inter_ret_right] at hn ⊢
      rcases hn.of_bind.cases with rfl | ⟨x, rfl⟩ | ⟨a, κ, ha, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨Tree.bot_bind _, Or.inl hr₁⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, y, hr₁, hr₂, Tree.ret_bind _ _⟩))
      · refine Or.inl ⟨a, κ, _, ⟨hr₁, noCh_node ha κ⟩, hr₂, ?_⟩
        rw [Tree.bind_node]
        congr 1
        funext b
        rw [inter_ret_right]
    · exact (hn _ e).elim
  · rcases Tree.cases d₁ with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨proof_interL_bot _, Or.inl hr₁⟩))
    · exact (h₁ x rfl).elim
    · rw [interL_node] at hn ⊢
      exact Or.inl ⟨a, κ, d₂, ⟨hr₁, noCh_node hn.proof_act_ne κ⟩, hr₂, rfl⟩
  · rcases Tree.cases d₂ with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨proof_interR_bot _, Or.inr hr₂⟩))
    · exact (h₂ y rfl).elim
    · rw [interR_node] at hn ⊢
      exact Or.inr (Or.inl ⟨a, κ, d₁, hr₁, ⟨hr₂, noCh_node hn.proof_act_ne κ⟩, rfl⟩)

theorem Le.proof_inter {ρ₁ : X → X' → Prop} {ρ₂ : Y → Y' → Prop} {c₁ : Tree S.R X}
    {c₁' : Tree S.R X'} {c₂ : Tree S.R Y} {c₂' : Tree S.R Y'} (h₁ : 𝒮.Le ρ₁ c₁ c₁')
    (h₂ : 𝒮.Le ρ₂ c₂ c₂') :
    𝒮.Le (fun p p' => ρ₁ p.1 p'.1 ∧ ρ₂ p.2 p'.2) (𝒮.inter c₁ c₂) (𝒮.inter c₁' c₂') := by
  refine Le.coind (fun u u' => ∃ c₁ c₁' c₂ c₂', 𝒮.Le ρ₁ c₁ c₁' ∧ 𝒮.Le ρ₂ c₂ c₂' ∧
    u = 𝒮.inter c₁ c₂ ∧ u' = 𝒮.inter c₁' c₂') ⟨c₁, c₁', c₂, c₂', h₁, h₂, rfl, rfl⟩ ?_
  rintro u u' ⟨c₁, c₁', c₂, c₂', h₁, h₂, rfl, rfl⟩
  refine ⟨fun p e => ?_, fun p' e => ?_, fun h hh => ?_⟩
  · obtain ⟨rfl, rfl⟩ := proof_inter_eq_ret e
    obtain ⟨x', rfl, hx⟩ := h₁.ret_inv
    obtain ⟨y', rfl, hy⟩ := h₂.ret_inv
    exact ⟨(x', y'), proof_inter_ret_ret x' y', hx, hy⟩
  · obtain ⟨rfl, rfl⟩ := proof_inter_eq_ret e
    obtain ⟨x, rfl⟩ := h₁.ret_inv_right
    obtain ⟨y, rfl⟩ := h₂.ret_inv_right
    exact ⟨(x, y), proof_inter_ret_ret x y⟩
  · rcases hh.proof_of_inter with ⟨a, κ, d₂, hc₁, hc₂, rfl⟩ | ⟨a, κ, d₁, hc₁, hc₂, rfl⟩ |
      ⟨rfl, hb | hb⟩ | ⟨x, y, hx, hy, rfl⟩
    · obtain ⟨h', hh', hm⟩ := h₁.head hc₁
      obtain ⟨κ', rfl, hκ⟩ := hm.node_left
      obtain ⟨d₂', hr₂', hd₂⟩ := h₂.reach_left hc₂
      exact ⟨_, proof_head_inter_left hh' hr₂',
        .node a fun b => Or.inl ⟨_, _, _, _, hκ b, hd₂, rfl, rfl⟩⟩
    · obtain ⟨h', hh', hm⟩ := h₂.head hc₂
      obtain ⟨κ', rfl, hκ⟩ := hm.node_left
      obtain ⟨d₁', hr₁', hd₁⟩ := h₁.reach_left hc₁
      exact ⟨_, proof_head_inter_right hr₁' hh',
        .node a fun b => Or.inl ⟨_, _, _, _, hd₁, hκ b, rfl, rfl⟩⟩
    · obtain ⟨h', hh', hm⟩ := h₁.head hb.head_bot
      obtain rfl := hm.bot_left
      exact ⟨_, proof_head_inter_bot_left hh'.1 c₂', .bot⟩
    · obtain ⟨h', hh', hm⟩ := h₂.head hb.head_bot
      obtain rfl := hm.bot_left
      exact ⟨_, proof_head_inter_bot_right c₁' hh'.1, .bot⟩
    · obtain ⟨h', hh', hm⟩ := h₁.head hx.head_ret
      obtain ⟨x', rfl, hx'⟩ := hm.ret_left
      obtain ⟨h'', hh'', hm'⟩ := h₂.head hy.head_ret
      obtain ⟨y', rfl, hy'⟩ := hm'.ret_left
      exact ⟨_, proof_head_inter_ret hh'.1 hh''.1, .ret ⟨hx', hy'⟩⟩

theorem proof_inter_comm_le (c₁ : Tree S.R X) (c₂ : Tree S.R Y) :
    𝒮.Le (fun p q => q = (p.2, p.1)) (𝒮.inter c₁ c₂) (𝒮.inter c₂ c₁) := by
  refine Le.coind (fun u u' => ∃ (c₁ : Tree S.R X) (c₂ : Tree S.R Y),
    u = 𝒮.inter c₁ c₂ ∧ u' = 𝒮.inter c₂ c₁) ⟨c₁, c₂, rfl, rfl⟩ ?_
  rintro u u' ⟨c₁, c₂, rfl, rfl⟩
  refine ⟨fun p e => ?_, fun p' e => ?_, fun h hh => ?_⟩
  · obtain ⟨rfl, rfl⟩ := proof_inter_eq_ret e
    exact ⟨_, proof_inter_ret_ret _ _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := proof_inter_eq_ret e
    exact ⟨_, proof_inter_ret_ret _ _⟩
  · rcases hh.proof_of_inter with ⟨a, κ, d₂, hc₁, hc₂, rfl⟩ | ⟨a, κ, d₁, hc₁, hc₂, rfl⟩ |
      ⟨rfl, hb | hb⟩ | ⟨x, y, hx, hy, rfl⟩
    · exact ⟨_, proof_head_inter_right hc₂ hc₁, .node a fun b => Or.inl ⟨_, _, rfl, rfl⟩⟩
    · exact ⟨_, proof_head_inter_left hc₂ hc₁, .node a fun b => Or.inl ⟨_, _, rfl, rfl⟩⟩
    · exact ⟨_, proof_head_inter_bot_right c₂ hb, .bot⟩
    · exact ⟨_, proof_head_inter_bot_left hb c₁, .bot⟩
    · exact ⟨_, proof_head_inter_ret hy hx, .ret rfl⟩

theorem proof_inter_assoc_le (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (c₃ : Tree S.R Z) :
    𝒮.Le (fun p q => q = (p.1.1, (p.1.2, p.2))) (𝒮.inter (𝒮.inter c₁ c₂) c₃)
      (𝒮.inter c₁ (𝒮.inter c₂ c₃)) := by
  refine Le.coind (fun u u' => ∃ (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (c₃ : Tree S.R Z),
    u = 𝒮.inter (𝒮.inter c₁ c₂) c₃ ∧ u' = 𝒮.inter c₁ (𝒮.inter c₂ c₃)) ⟨c₁, c₂, c₃, rfl, rfl⟩ ?_
  rintro u u' ⟨c₁, c₂, c₃, rfl, rfl⟩
  refine ⟨fun p e => ?_, fun p' e => ?_, fun h hh => ?_⟩
  · obtain ⟨e₁, rfl⟩ := proof_inter_eq_ret e
    obtain ⟨rfl, rfl⟩ := proof_inter_eq_ret e₁
    exact ⟨_, by rw [proof_inter_ret_ret, proof_inter_ret_ret], rfl⟩
  · obtain ⟨rfl, e₁⟩ := proof_inter_eq_ret e
    obtain ⟨rfl, rfl⟩ := proof_inter_eq_ret e₁
    exact ⟨_, by rw [proof_inter_ret_ret, proof_inter_ret_ret]⟩
  · rcases hh.proof_of_inter with ⟨a, K, d₃, hT, hc₃, rfl⟩ | ⟨a, κ, T', hT, hc₃, rfl⟩ |
      ⟨rfl, hb | hb⟩ | ⟨p, z, hp, hz, rfl⟩
    · -- an action of `c₁ ∥ c₂`
      rcases hT.proof_of_inter with ⟨a', κ, d₂, hc₁, hc₂, e⟩ | ⟨a', κ, d₁, hc₁, hc₂, e⟩ |
        ⟨e, -⟩ | ⟨x, y, -, -, e⟩
      · obtain rfl := Tree.node_act_inj e
        obtain rfl := Tree.node_inj e
        exact ⟨_, proof_head_inter_left hc₁ (hc₂.proof_inter hc₃),
          .node _ fun b => Or.inl ⟨_, _, _, rfl, rfl⟩⟩
      · obtain rfl := Tree.node_act_inj e
        obtain rfl := Tree.node_inj e
        exact ⟨_, proof_head_inter_right hc₁ (proof_head_inter_left hc₂ hc₃),
          .node _ fun b => Or.inl ⟨_, _, _, rfl, rfl⟩⟩
      · exact (Tree.bot_ne_node _ _ e.symm).elim
      · exact (Tree.ret_ne_node _ _ _ e.symm).elim
    · -- an action of `c₃`
      obtain ⟨d₁, d₂, hr₁, hr₂, hf⟩ := hT.proof_of_inter
      refine ⟨_, proof_head_inter_right hr₁ (proof_head_inter_right hr₂ hc₃), .node a fun b => ?_⟩
      rcases hf with rfl | ⟨h₁, h₂, hT'⟩
      · exact Or.inl ⟨_, _, _, rfl, rfl⟩
      · refine Or.inr (Or.inr ⟨𝒮.inter (𝒮.inter d₁ d₂) (κ b), ?_, fun q e => ?_,
          _, _, _, rfl, rfl⟩)
        · exact Reach.proof_inter (IForm.proof_reach (Or.inr ⟨h₁, h₂, hT'⟩)) (Reach.refl _)
        · rcases hT' with rfl | rfl
          · exact proof_interL_ne_ret h₁ d₂ _ (proof_inter_eq_ret e).1
          · exact proof_interR_ne_ret d₁ h₂ _ (proof_inter_eq_ret e).1
    · rcases hb.head_bot.proof_of_inter with ⟨a', κ, d₂, -, -, e⟩ | ⟨a', κ, d₁, -, -, e⟩ |
        ⟨-, hb | hb⟩ | ⟨x, y, -, -, e⟩
      · exact (Tree.bot_ne_node _ _ e).elim
      · exact (Tree.bot_ne_node _ _ e).elim
      · exact ⟨_, proof_head_inter_bot_left hb _, .bot⟩
      · exact ⟨_, proof_head_inter_bot_right c₁ (proof_head_inter_bot_left hb c₃).1, .bot⟩
      · exact (Tree.bot_ne_ret _ e).elim
    · exact ⟨_, proof_head_inter_bot_right c₁ (proof_head_inter_bot_right c₂ hb).1, .bot⟩
    · rcases hp.head_ret.proof_of_inter with ⟨a', κ, d₂, -, -, e⟩ | ⟨a', κ, d₁, -, -, e⟩ |
        ⟨e, -⟩ | ⟨x, y, hx, hy, e⟩
      · exact (Tree.ret_ne_node _ _ _ e).elim
      · exact (Tree.ret_ne_node _ _ _ e).elim
      · exact (Tree.bot_ne_ret _ e.symm).elim
      · obtain rfl := Tree.ret_inj e
        exact ⟨_, proof_head_inter_ret hx (proof_head_inter_ret hy hz).1, .ret rfl⟩

theorem proof_inter_assoc_ge (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (c₃ : Tree S.R Z) :
    𝒮.Le (fun q p => q = (p.1.1, (p.1.2, p.2))) (𝒮.inter c₁ (𝒮.inter c₂ c₃))
      (𝒮.inter (𝒮.inter c₁ c₂) c₃) := by
  -- c₁ ∥ (c₂ ∥ c₃) ≤ (c₂ ∥ c₃) ∥ c₁ ≤ (c₃ ∥ c₂) ∥ c₁ ≤ c₃ ∥ (c₂ ∥ c₁) ≤ (c₂ ∥ c₁) ∥ c₃ ≤ (c₁ ∥ c₂) ∥ c₃
  have s₁ := proof_inter_comm_le (𝒮 := 𝒮) c₁ (𝒮.inter c₂ c₃)
  have s₂ := (proof_inter_comm_le (𝒮 := 𝒮) c₂ c₃).proof_inter (Le.refl c₁)
  have s₃ := proof_inter_assoc_le (𝒮 := 𝒮) c₃ c₂ c₁
  have s₄ := proof_inter_comm_le (𝒮 := 𝒮) c₃ (𝒮.inter c₂ c₁)
  have s₅ := (proof_inter_comm_le (𝒮 := 𝒮) c₂ c₁).proof_inter (Le.refl c₃)
  refine (((s₁.trans s₂).trans s₃).trans s₄).trans' s₅ ?_
  rintro ⟨x₁, x₂, x₃⟩ y ⟨⟨z₁, z₂⟩, z₃⟩ ⟨y₃, ⟨⟨⟨a, b⟩, c⟩, ⟨y₁, rfl, e₂, e₂'⟩, rfl⟩, rfl⟩ ⟨e₅, e₅'⟩
  simp only [Prod.mk.injEq] at e₂ e₂' e₅ e₅' ⊢
  obtain ⟨rfl, rfl⟩ := e₂
  obtain ⟨rfl, rfl⟩ := e₅
  subst e₂' e₅'
  exact ⟨rfl, rfl, rfl⟩

end Sched

end Machine

end SSA
