module

public import Silmaril.SSA.Krishnaswami.Par.ChSpawn.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChSpawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u}

attribute [local instance] instNominalPUnit

namespace Sched

variable {𝒮 : M.Sched}

theorem proof_finSupp_join2 {t₁ t₂ : Tree S.R PUnit.{u + 1}} (h₁ : Tree.FinSupp 𝔸 t₁)
    (h₂ : Tree.FinSupp 𝔸 t₂) : Tree.FinSupp 𝔸 (𝒮.join2 t₁ t₂) := by
  obtain ⟨s₁, h₁⟩ := h₁
  obtain ⟨s₂, h₂⟩ := h₂
  refine ⟨s₁ ∪ s₂, fun π hπ => ?_⟩
  rw [𝒮.smul_join2, h₁ π fun a ha => hπ a (by simp [Finset.mem_coe.1 ha]),
    h₂ π fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])]

theorem Le.proof_join2 {t₁ t₁' t₂ t₂' : Tree S.R PUnit.{u + 1}} (h₁ : 𝒮.Le Eq t₁ t₁')
    (h₂ : 𝒮.Le Eq t₂ t₂') : 𝒮.Le Eq (𝒮.join2 t₁ t₂) (𝒮.join2 t₁' t₂') :=
  (h₁.inter h₂).bind fun _ _ _ => Le.ret rfl

theorem proof_join2_assoc_le (t₁ t₂ t₃ : Tree S.R PUnit.{u + 1}) :
    𝒮.Le Eq (𝒮.join2 (𝒮.join2 t₁ t₂) t₃) (𝒮.join2 t₁ (𝒮.join2 t₂ t₃)) := by
  have s₁ := (Le.map_left (𝒮 := 𝒮) (fun _ => PUnit.unit) (𝒮.inter t₁ t₂)).inter (Le.refl t₃)
  have s₂ := inter_assoc_le (𝒮 := 𝒮) t₁ t₂ t₃
  have s₃ := (Le.refl (𝒮 := 𝒮) t₁).inter
    (Le.map_right (𝒮 := 𝒮) (fun _ => PUnit.unit) (𝒮.inter t₂ t₃))
  exact ((s₁.trans s₂).trans s₃).bind fun _ _ _ => Le.ret rfl

theorem proof_join2_assoc_ge (t₁ t₂ t₃ : Tree S.R PUnit.{u + 1}) :
    𝒮.Le Eq (𝒮.join2 t₁ (𝒮.join2 t₂ t₃)) (𝒮.join2 (𝒮.join2 t₁ t₂) t₃) := by
  have s₁ := (Le.refl (𝒮 := 𝒮) t₁).inter
    (Le.map_left (𝒮 := 𝒮) (fun _ => PUnit.unit) (𝒮.inter t₂ t₃))
  have s₂ := inter_assoc_ge (𝒮 := 𝒮) t₁ t₂ t₃
  have s₃ := (Le.map_right (𝒮 := 𝒮) (fun _ => PUnit.unit) (𝒮.inter t₁ t₂)).inter (Le.refl t₃)
  exact ((s₁.trans s₂).trans s₃).bind fun _ _ _ => Le.ret rfl

theorem Reach.proof_join2 {t₁ e₁ t₂ e₂ : Tree S.R PUnit.{u + 1}} (h₁ : 𝒮.Reach t₁ e₁)
    (h₂ : 𝒮.Reach t₂ e₂) : 𝒮.Reach (𝒮.join2 t₁ t₂) (𝒮.join2 e₁ e₂) := (h₁.inter h₂).bind _

theorem JForm.proof_join2 (e₁ e₂ : Tree S.R PUnit.{u + 1}) : 𝒮.JForm e₁ e₂ (𝒮.join2 e₁ e₂) :=
  ⟨_, Or.inl rfl, rfl⟩

theorem JForm.proof_reach {e₁ e₂ J : Tree S.R PUnit.{u + 1}} (h : 𝒮.JForm e₁ e₂ J) :
    𝒮.Reach (𝒮.join2 e₁ e₂) J := by
  obtain ⟨T, hT, rfl⟩ := h
  exact hT.reach.bind _

theorem JForm.proof_le {e₁ e₂ J : Tree S.R PUnit.{u + 1}} (h : 𝒮.JForm e₁ e₂ J) :
    𝒮.Le Eq J (𝒮.join2 e₁ e₂) := by
  have hr := h.proof_reach
  obtain ⟨T, hT, rfl⟩ := h
  rcases hT with rfl | ⟨h₁, h₂, rfl | rfl⟩
  · exact Le.refl _
  · exact hr.le (Tree.bind_ne_ret (interL_ne_ret h₁ e₂) _)
  · exact hr.le (Tree.bind_ne_ret (interR_ne_ret e₁ h₂) _)

theorem Reach.proof_of_jform {e₁ e₂ J J' : Tree S.R PUnit.{u + 1}} (hr : 𝒮.Reach J J')
    (hf : 𝒮.JForm e₁ e₂ J) :
    ∃ e₁' e₂', 𝒮.Reach e₁ e₁' ∧ 𝒮.Reach e₂ e₂' ∧ 𝒮.JForm e₁' e₂' J' := by
  obtain ⟨T, hT, rfl⟩ := hf
  rcases hr.of_bind T rfl with ⟨T', hr', rfl⟩ | ⟨p, hr', hk⟩
  · obtain ⟨d₁, d₂, h₁, h₂, hf'⟩ := hr'.of_iform hT
    exact ⟨d₁, d₂, h₁, h₂, T', hf', rfl⟩
  · obtain ⟨d₁, d₂, h₁, h₂, hf'⟩ := hr'.of_iform hT
    refine ⟨d₁, d₂, h₁, h₂, _, hf', ?_⟩
    rw [hk.ret_eq, Tree.ret_bind]

theorem proof_head_join2_left {t₁ t₂ e₂ : Tree S.R PUnit.{u + 1}} {a : S.Act}
    {κ : S.R a → Tree S.R PUnit.{u + 1}} (h₁ : 𝒮.Head t₁ (Tree.node a κ))
    (h₂ : 𝒮.Reach t₂ e₂) :
    𝒮.Head (𝒮.join2 t₁ t₂) (Tree.node a fun b => 𝒮.join2 (κ b) e₂) := by
  have := (head_inter_left h₁ h₂).bind (fun x e => Tree.ret_ne_node _ _ _ e.symm)
    fun _ => (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1})
  rwa [Tree.bind_node] at this

theorem proof_head_join2_right {t₁ e₁ t₂ : Tree S.R PUnit.{u + 1}} {a : S.Act}
    {κ : S.R a → Tree S.R PUnit.{u + 1}} (h₁ : 𝒮.Reach t₁ e₁)
    (h₂ : 𝒮.Head t₂ (Tree.node a κ)) :
    𝒮.Head (𝒮.join2 t₁ t₂) (Tree.node a fun b => 𝒮.join2 e₁ (κ b)) := by
  have := (head_inter_right h₁ h₂).bind (fun x e => Tree.ret_ne_node _ _ _ e.symm)
    fun _ => (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1})
  rwa [Tree.bind_node] at this

theorem proof_reach_join2_bot_left {t₁ : Tree S.R PUnit.{u + 1}} (h₁ : 𝒮.Reach t₁ ⊥)
    (t₂ : Tree S.R PUnit.{u + 1}) : 𝒮.Reach (𝒮.join2 t₁ t₂) ⊥ := by
  have := (head_inter_bot_left h₁ t₂).1.bind
    fun _ => (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1})
  rwa [Tree.bot_bind] at this

theorem proof_reach_join2_bot_right (t₁ : Tree S.R PUnit.{u + 1}) {t₂ : Tree S.R PUnit.{u + 1}}
    (h₂ : 𝒮.Reach t₂ ⊥) : 𝒮.Reach (𝒮.join2 t₁ t₂) ⊥ := by
  have := (head_inter_bot_right t₁ h₂).1.bind
    fun _ => (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1})
  rwa [Tree.bot_bind] at this

theorem Head.proof_of_join2 {t₁ t₂ h : Tree S.R PUnit.{u + 1}} (hh : 𝒮.Head (𝒮.join2 t₁ t₂) h) :
    (∃ (a : S.Act) (κ : S.R a → Tree S.R PUnit.{u + 1}) (e₂ : Tree S.R PUnit.{u + 1}),
        𝒮.Head t₁ (Tree.node a κ) ∧ 𝒮.Reach t₂ e₂ ∧
        h = Tree.node a fun b => 𝒮.join2 (κ b) e₂) ∨
      (∃ (a : S.Act) (κ : S.R a → Tree S.R PUnit.{u + 1}) (e₁ : Tree S.R PUnit.{u + 1}),
        𝒮.Reach t₁ e₁ ∧ 𝒮.Head t₂ (Tree.node a κ) ∧
        h = Tree.node a fun b => 𝒮.join2 e₁ (κ b)) ∨
      (h = ⊥ ∧ (𝒮.Reach t₁ ⊥ ∨ 𝒮.Reach t₂ ⊥)) ∨ h = Tree.ret PUnit.unit := by
  rcases Head.of_bind hh with ⟨p, -, hk⟩ | ⟨h₀, hh₀, hn, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ((noCh_ret _).head_eq hk)))
  · rcases hh₀.of_inter with ⟨a, κ, d₂, hc₁, hc₂, rfl⟩ | ⟨a, κ, d₁, hc₁, hc₂, rfl⟩ |
      ⟨rfl, hb⟩ | ⟨x, y, -, -, rfl⟩
    · exact Or.inl ⟨a, κ, d₂, hc₁, hc₂, Tree.bind_node _ _ _⟩
    · exact Or.inr (Or.inl ⟨a, κ, d₁, hc₁, hc₂, Tree.bind_node _ _ _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Tree.bot_bind _, hb⟩))
    · exact (hn _ rfl).elim

theorem proof_race_join2_le {t₁ t₂ : Tree S.R PUnit.{u + 1}} (h₁ : Tree.FinSupp 𝔸 t₁)
    (h₂ : Tree.FinSupp 𝔸 t₂) (d : Tree S.R Z) :
    𝒮.Le (fun p q => q.1.1 = p.1 ∧ 𝒮.Le Eq p.2.1 (𝒮.join2 q.2.1 q.1.2.1))
      (𝒮.race (𝒮.join2 t₁ t₂) d) (𝒮.race t₁ (𝒮.race t₂ d)) := by
  refine Le.coind (fun u u' => ∃ (e₁ e₂ J : Tree S.R PUnit.{u + 1}) (d : Tree S.R Z),
    Tree.FinSupp 𝔸 e₁ ∧ Tree.FinSupp 𝔸 e₂ ∧ 𝒮.JForm e₁ e₂ J ∧ u = 𝒮.race J d ∧
      u' = 𝒮.race e₁ (𝒮.race e₂ d)) ⟨t₁, t₂, _, d, h₁, h₂, JForm.proof_join2 t₁ t₂, rfl, rfl⟩ ?_
  rintro u u' ⟨e₁, e₂, J, d, h₁, h₂, hJ, rfl, rfl⟩
  have hJfs : Tree.FinSupp 𝔸 J := hJ.proof_reach.finSupp (proof_finSupp_join2 h₁ h₂)
  -- the end, when the threads are of the form of `f₁ ∥ f₂`
  have hres : ∀ (z : Z) (f₁ f₂ J' : Tree S.R PUnit.{u + 1}), Tree.FinSupp 𝔸 f₁ →
      Tree.FinSupp 𝔸 f₂ → 𝒮.JForm f₁ f₂ J' →
      ((z, Tree.fs 𝔸 f₂), Tree.fs 𝔸 f₁).1.1 = (z, Tree.fs 𝔸 J').1 ∧
        𝒮.Le Eq (z, Tree.fs 𝔸 J').2.1
          (𝒮.join2 ((z, Tree.fs 𝔸 f₂), Tree.fs 𝔸 f₁).2.1
            ((z, Tree.fs 𝔸 f₂), Tree.fs 𝔸 f₁).1.2.1) := by
    intro z f₁ f₂ J' hf₁ hf₂ hJ'
    refine ⟨rfl, ?_⟩
    show 𝒮.Le Eq (Tree.fs 𝔸 J').1 (𝒮.join2 (Tree.fs 𝔸 f₁).1 (Tree.fs 𝔸 f₂).1)
    rw [(hJ'.proof_reach.finSupp (proof_finSupp_join2 hf₁ hf₂)).fs_val, hf₁.fs_val, hf₂.fs_val]
    exact hJ'.proof_le
  refine ⟨fun p e => ?_, fun q e => ?_, fun h hh => ?_⟩
  · obtain ⟨rfl, hp⟩ := race_eq_ret e
    refine ⟨_, by rw [race_ret, race_ret], ?_⟩
    rw [hp]
    exact hres _ e₁ e₂ J h₁ h₂ hJ
  · obtain ⟨e', -⟩ := race_eq_ret e
    obtain ⟨rfl, -⟩ := race_eq_ret e'
    exact ⟨_, race_ret _ _ _⟩
  · rcases hh.of_race with ⟨z, rfl, rfl⟩ | ⟨hd, hcase⟩
    · refine ⟨_, ?_, .ret (hres z e₁ e₂ J h₁ h₂ hJ)⟩
      rw [race_ret, race_ret]
      exact head_ret _
    · have hD : ∀ (f : Tree S.R PUnit.{u + 1}) (p : Z × Th 𝔸 S), 𝒮.race f d ≠ Tree.ret p :=
        fun f p => race_ne_ret f hd p
      rcases hcase with ⟨z, J', hr₁, hr₂, rfl⟩ | ⟨a, K, d₁, hc₁, hr₂, hd₁, rfl⟩ |
        ⟨a, κ, J', hr₁, hc₂, rfl⟩ | ⟨rfl, hb | hb⟩
      · -- the main tree ends
        obtain ⟨f₁, f₂, hf₁, hf₂, hJ'⟩ := hr₁.proof_of_jform hJ
        exact ⟨_, head_race_end hf₁ (head_race_end hf₂ hr₂ hd).1 (hD e₂),
          .ret (hres z f₁ f₂ J' (hf₁.finSupp h₁) (hf₂.finSupp h₂) hJ')⟩
      · -- an action of one of the two threads
        rcases (hc₁.of_reach hJ.proof_reach).proof_of_join2 with ⟨a', κ, f₂, hk₁, hk₂, e⟩ |
          ⟨a', κ, f₁, hk₁, hk₂, e⟩ | ⟨e, -⟩ | e
        · obtain rfl := Tree.node_act_inj e
          obtain rfl := Tree.node_inj e
          exact ⟨_, head_race_left hk₁ (hk₂.race hr₂ hd) (race_ne_ret f₂ hd₁),
            .node _ fun b => Or.inl ⟨_, _, _, _, (hk₁.1.finSupp h₁).sub b, hk₂.finSupp h₂,
              JForm.proof_join2 _ _, rfl, rfl⟩⟩
        · obtain rfl := Tree.node_act_inj e
          obtain rfl := Tree.node_inj e
          exact ⟨_, head_race_right hk₁ (head_race_left hk₂ hr₂ hd₁),
            .node _ fun b => Or.inl ⟨_, _, _, _, hk₁.finSupp h₁, (hk₂.1.finSupp h₂).sub b,
              JForm.proof_join2 _ _, rfl, rfl⟩⟩
        · exact (Tree.bot_ne_node _ _ e.symm).elim
        · exact (Tree.ret_ne_node _ _ _ e.symm).elim
      · -- an action of the main tree
        obtain ⟨f₁, f₂, hf₁, hf₂, hJ'⟩ := hr₁.proof_of_jform hJ
        exact ⟨_, head_race_right hf₁ (head_race_right hf₂ hc₂),
          .node _ fun b => Or.inl ⟨_, _, _, _, hf₁.finSupp h₁, hf₂.finSupp h₂, hJ', rfl, rfl⟩⟩
      · rcases (hb.head_bot.of_reach hJ.proof_reach).proof_of_join2 with ⟨a', κ, f₂, -, -, e⟩ |
          ⟨a', κ, f₁, -, -, e⟩ | ⟨-, hb | hb⟩ | e
        · exact (Tree.bot_ne_node _ _ e).elim
        · exact (Tree.bot_ne_node _ _ e).elim
        · exact ⟨_, head_race_bot_left hb (hD e₂), .bot⟩
        · exact ⟨_, head_race_bot_right e₁ (head_race_bot_left hb hd).1, .bot⟩
        · exact (Tree.bot_ne_ret _ e).elim
      · exact ⟨_, head_race_bot_right e₁ (head_race_bot_right e₂ hb).1, .bot⟩

theorem proof_race_join2_ge {t₁ t₂ : Tree S.R PUnit.{u + 1}} (h₁ : Tree.FinSupp 𝔸 t₁)
    (h₂ : Tree.FinSupp 𝔸 t₂) (d : Tree S.R Z) :
    𝒮.Le (fun q p => q.1.1 = p.1 ∧ 𝒮.Le Eq (𝒮.join2 q.2.1 q.1.2.1) p.2.1)
      (𝒮.race t₁ (𝒮.race t₂ d)) (𝒮.race (𝒮.join2 t₁ t₂) d) := by
  refine Le.coind (fun u u' => ∃ (e₁ e₂ : Tree S.R PUnit.{u + 1}) (d : Tree S.R Z),
    Tree.FinSupp 𝔸 e₁ ∧ Tree.FinSupp 𝔸 e₂ ∧ u = 𝒮.race e₁ (𝒮.race e₂ d) ∧
      u' = 𝒮.race (𝒮.join2 e₁ e₂) d) ⟨t₁, t₂, d, h₁, h₂, rfl, rfl⟩ ?_
  rintro u u' ⟨e₁, e₂, d, h₁, h₂, rfl, rfl⟩
  have hres : ∀ (z : Z) (f₁ f₂ : Tree S.R PUnit.{u + 1}), Tree.FinSupp 𝔸 f₁ →
      Tree.FinSupp 𝔸 f₂ →
      ((z, Tree.fs 𝔸 f₂), Tree.fs 𝔸 f₁).1.1 = (z, Tree.fs 𝔸 (𝒮.join2 f₁ f₂)).1 ∧
        𝒮.Le Eq (𝒮.join2 ((z, Tree.fs 𝔸 f₂), Tree.fs 𝔸 f₁).2.1
            ((z, Tree.fs 𝔸 f₂), Tree.fs 𝔸 f₁).1.2.1)
          (z, Tree.fs 𝔸 (𝒮.join2 f₁ f₂)).2.1 := by
    intro z f₁ f₂ hf₁ hf₂
    refine ⟨rfl, ?_⟩
    show 𝒮.Le Eq (𝒮.join2 (Tree.fs 𝔸 f₁).1 (Tree.fs 𝔸 f₂).1) (Tree.fs 𝔸 (𝒮.join2 f₁ f₂)).1
    rw [(proof_finSupp_join2 hf₁ hf₂).fs_val, hf₁.fs_val, hf₂.fs_val]
    exact Le.refl _
  refine ⟨fun q e => ?_, fun p e => ?_, fun h hh => ?_⟩
  · obtain ⟨e', hq⟩ := race_eq_ret e
    obtain ⟨rfl, hq'⟩ := race_eq_ret e'
    refine ⟨_, race_ret _ _ _, ?_⟩
    rw [hq, hq']
    exact hres _ e₁ e₂ h₁ h₂
  · obtain ⟨rfl, -⟩ := race_eq_ret e
    exact ⟨_, by rw [race_ret, race_ret]⟩
  · by_cases hz : ∃ z, d = Tree.ret z
    · obtain ⟨z, rfl⟩ := hz
      have hh' := hh.1
      rw [race_ret, race_ret] at hh'
      rw [hh'.ret_eq, race_ret]
      exact ⟨_, head_ret _, .ret (hres z e₁ e₂ h₁ h₂)⟩
    · have hd : ∀ z, d ≠ Tree.ret z := fun z e => hz ⟨z, e⟩
      have hD : ∀ (f : Tree S.R PUnit.{u + 1}) (p : Z × Th 𝔸 S), 𝒮.race f d ≠ Tree.ret p :=
        fun f p => race_ne_ret f hd p
      rcases hh.of_race with ⟨p, e, -⟩ | ⟨-, hcase⟩
      · exact (hD e₂ p e).elim
      · rcases hcase with ⟨p, f₁, hr₁, hr₂, rfl⟩ | ⟨a, κ, D', hc₁, hr₂, hD', rfl⟩ |
          ⟨a, K, f₁, hr₁, hc₂, rfl⟩ | ⟨rfl, hb | hb⟩
        · -- the inner race ends
          rcases hr₂.head_ret.of_race with ⟨z, e, -⟩ | ⟨-, ⟨z, f₂, hf₂, hz', e⟩ |
            ⟨a, κ, d', -, -, -, e⟩ | ⟨a, κ, t', -, -, e⟩ | ⟨e, -⟩⟩
          · exact (hd z e).elim
          · obtain rfl := Tree.ret_inj e
            exact ⟨_, head_race_end (hr₁.proof_join2 hf₂) hz' hd,
              .ret (hres z f₁ f₂ (hr₁.finSupp h₁) (hf₂.finSupp h₂))⟩
          · exact (Tree.ret_ne_node _ _ _ e).elim
          · exact (Tree.ret_ne_node _ _ _ e).elim
          · exact (Tree.bot_ne_ret _ e.symm).elim
        · -- an action of the first thread
          obtain ⟨f₂, d', hf₂, hd', hf⟩ := hr₂.of_race
          have hd'' : ∀ z, d' ≠ Tree.ret z := by
            rcases hf with rfl | ⟨-, hd'', -⟩
            · rintro z rfl
              exact hD' _ (race_ret _ _ _)
            · exact hd''
          refine ⟨_, head_race_left (proof_head_join2_left hc₁ hf₂) hd' hd'', .node _ fun b => ?_⟩
          refine Or.inr (Or.inr ⟨𝒮.race (κ b) (𝒮.race f₂ d'), hf.reach.race_right _,
            race_ne_ret _ hD', _, _, _, (hc₁.1.finSupp h₁).sub b, hf₂.finSupp h₂, rfl, rfl⟩)
        · -- an action of the inner race
          rcases hc₂.of_race with ⟨z, e, -⟩ | ⟨-, ⟨z, f₂, -, -, e⟩ |
            ⟨a', κ, d', hk₂, hd', hd'', e⟩ | ⟨a', κ, f₂, hf₂, hk, e⟩ | ⟨e, -⟩⟩
          · exact (hd z e).elim
          · exact (Tree.ret_ne_node _ _ _ e.symm).elim
          · obtain rfl := Tree.node_act_inj e
            obtain rfl := Tree.node_inj e
            exact ⟨_, head_race_left (proof_head_join2_right hr₁ hk₂) hd' hd'', .node _ fun b =>
              Or.inl ⟨_, _, _, hr₁.finSupp h₁, (hk₂.1.finSupp h₂).sub b, rfl, rfl⟩⟩
          · obtain rfl := Tree.node_act_inj e
            obtain rfl := Tree.node_inj e
            exact ⟨_, head_race_right (hr₁.proof_join2 hf₂) hk, .node _ fun b =>
              Or.inl ⟨_, _, _, hr₁.finSupp h₁, hf₂.finSupp h₂, rfl, rfl⟩⟩
          · exact (Tree.bot_ne_node _ _ e.symm).elim
        · exact ⟨_, head_race_bot_left (proof_reach_join2_bot_left hb e₂) hd, .bot⟩
        · rcases hb.head_bot.of_race with ⟨z, e, -⟩ | ⟨-, ⟨z, f₂, -, -, e⟩ |
            ⟨a', κ, d', -, -, -, e⟩ | ⟨a', κ, f₂, -, -, e⟩ | ⟨-, hb | hb⟩⟩
          · exact (hd z e).elim
          · exact (Tree.bot_ne_ret _ e).elim
          · exact (Tree.bot_ne_node _ _ e).elim
          · exact (Tree.bot_ne_node _ _ e).elim
          · exact ⟨_, head_race_bot_left (proof_reach_join2_bot_right e₁ hb) hd, .bot⟩
          · exact ⟨_, head_race_bot_right _ hb, .bot⟩

theorem proof_after_le {q q' : (Y × Th 𝔸 S) × Th 𝔸 S} (h₁ : 𝒮.resLe q.1 q'.1)
    (h₂ : 𝒮.Le Eq q.2.1 q'.2.1) : 𝒮.RLe (𝒮.after q) (𝒮.after q') := by
  refine Le.ret ⟨h₁.1, ?_⟩
  show 𝒮.Le Eq (Tree.fs 𝔸 (𝒮.join2 q.2.1 q.1.2.1)).1 (Tree.fs 𝔸 (𝒮.join2 q'.2.1 q'.1.2.1)).1
  rw [(proof_finSupp_join2 q.2.2 q.1.2.2).fs_val, (proof_finSupp_join2 q'.2.2 q'.1.2.2).fs_val]
  exact Le.proof_join2 h₂ h₁.2

theorem RLe.proof_seqS {c c' : Tree S.R (X × Th 𝔸 S)} {k k' : X → Tree S.R (Y × Th 𝔸 S)}
    (h : 𝒮.RLe c c') (hk : ∀ x, 𝒮.RLe (k x) (k' x)) : 𝒮.RLe (𝒮.seqS c k) (𝒮.seqS c' k') := by
  refine Le.bind h ?_
  rintro ⟨x, T⟩ ⟨x', T'⟩ ⟨e, hT⟩
  have e' : x = x' := e
  subst e'
  exact (Le.race T.2 T'.2 hT (hk x)).bind fun q q' hq => proof_after_le hq.1 hq.2

theorem RLe.proof_spawnR {t t' : Tree S.R PUnit.{u + 1}} (ht : Tree.FinSupp 𝔸 t)
    (ht' : Tree.FinSupp 𝔸 t') (h : 𝒮.Le Eq t t') : 𝒮.RLe (spawnR 𝔸 t) (spawnR 𝔸 t') := by
  refine Le.ret ⟨rfl, ?_⟩
  show 𝒮.Le Eq (Tree.fs 𝔸 t).1 (Tree.fs 𝔸 t').1
  rw [ht.fs_val, ht'.fs_val]
  exact h

section Assoc

variable (c : Tree S.R (X × Th 𝔸 S)) (k : X → Tree S.R (Y × Th 𝔸 S))
  (k' : Y → Tree S.R (Z × Th 𝔸 S))

theorem proof_seqS_seqS_left : 𝒮.seqS (𝒮.seqS c k) k' =
    c.bind fun p => (𝒮.race p.2.1 (k p.1)).bind fun r => (𝒮.after r).bind (𝒮.thenS k') := by
  show (c.bind fun p => (𝒮.race p.2.1 (k p.1)).bind 𝒮.after).bind (𝒮.thenS k') = _
  rw [Tree.bind_assoc]
  congr 1
  funext p
  rw [Tree.bind_assoc]

theorem proof_seqS_seqS_right : (𝒮.seqS c fun x => 𝒮.seqS (k x) k') =
    c.bind fun p => (𝒮.race p.2.1 (k p.1)).bind fun r =>
      (𝒮.race r.2.1 (𝒮.thenS k' r.1)).bind 𝒮.after := by
  show (c.bind fun p => (𝒮.race p.2.1 ((k p.1).bind (𝒮.thenS k'))).bind 𝒮.after) = _
  congr 1
  funext p
  rw [race_bind p.2.2, Tree.bind_assoc]

theorem proof_after_thenS (r : (Y × Th 𝔸 S) × Th 𝔸 S) : (𝒮.after r).bind (𝒮.thenS k') =
    (𝒮.race (𝒮.join2 r.2.1 r.1.2.1) (k' r.1.1)).bind 𝒮.after := by
  show (Tree.ret (r.1.1, Tree.fs 𝔸 (𝒮.join2 r.2.1 r.1.2.1))).bind (𝒮.thenS k') = _
  rw [Tree.ret_bind]
  show (𝒮.race (Tree.fs 𝔸 (𝒮.join2 r.2.1 r.1.2.1)).1 (k' r.1.1)).bind 𝒮.after = _
  rw [(proof_finSupp_join2 r.2.2 r.1.2.2).fs_val]

theorem proof_race_thenS (r : (Y × Th 𝔸 S) × Th 𝔸 S) :
    (𝒮.race r.2.1 (𝒮.thenS k' r.1)).bind 𝒮.after =
      (𝒮.race r.2.1 (𝒮.race r.1.2.1 (k' r.1.1))).bind fun s =>
        𝒮.after ((s.1.1.1, Tree.fs 𝔸 (𝒮.join2 s.1.2.1 s.1.1.2.1)), s.2) := by
  show (𝒮.race r.2.1 ((𝒮.race r.1.2.1 (k' r.1.1)).bind 𝒮.after)).bind 𝒮.after = _
  rw [race_bind r.2.2, Tree.bind_assoc]
  congr 1
  funext s
  show (𝒮.race s.2.1 (Tree.ret (s.1.1.1, Tree.fs 𝔸 (𝒮.join2 s.1.2.1 s.1.1.2.1)))).bind
    𝒮.after = _
  rw [race_ret, Tree.ret_bind, fs_val_self]

theorem proof_seqS_assoc_le :
    𝒮.RLe (𝒮.seqS (𝒮.seqS c k) k') (𝒮.seqS c fun x => 𝒮.seqS (k x) k') := by
  rw [proof_seqS_seqS_left, proof_seqS_seqS_right]
  refine Le.bind (Le.refl c) ?_
  rintro p _ rfl
  refine Le.bind (Le.refl _) ?_
  rintro r _ rfl
  rw [proof_after_thenS, proof_race_thenS]
  refine Le.bind (proof_race_join2_le r.2.2 r.1.2.2 (k' r.1.1)) ?_
  rintro q s ⟨e, hle⟩
  have e₁ : q.1.1 = s.1.1.1 := congrArg Prod.fst e.symm
  refine Le.ret ⟨e₁, ?_⟩
  show 𝒮.Le Eq (Tree.fs 𝔸 (𝒮.join2 q.2.1 q.1.2.1)).1
    (Tree.fs 𝔸 (𝒮.join2 s.2.1 (Tree.fs 𝔸 (𝒮.join2 s.1.2.1 s.1.1.2.1)).1)).1
  rw [(proof_finSupp_join2 s.1.2.2 s.1.1.2.2).fs_val, (proof_finSupp_join2 q.2.2 q.1.2.2).fs_val,
    (proof_finSupp_join2 s.2.2 (proof_finSupp_join2 s.1.2.2 s.1.1.2.2)).fs_val, ← e]
  exact (Le.proof_join2 hle (Le.refl _)).trans' (proof_join2_assoc_le _ _ _) fun _ _ _ e e' => e.trans e'

theorem proof_seqS_assoc_ge :
    𝒮.RLe (𝒮.seqS c fun x => 𝒮.seqS (k x) k') (𝒮.seqS (𝒮.seqS c k) k') := by
  rw [proof_seqS_seqS_left, proof_seqS_seqS_right]
  refine Le.bind (Le.refl c) ?_
  rintro p _ rfl
  refine Le.bind (Le.refl _) ?_
  rintro r _ rfl
  rw [proof_after_thenS, proof_race_thenS]
  refine Le.bind (proof_race_join2_ge r.2.2 r.1.2.2 (k' r.1.1)) ?_
  rintro s q ⟨e, hle⟩
  have e₁ : s.1.1.1 = q.1.1 := congrArg Prod.fst e
  refine Le.ret ⟨e₁, ?_⟩
  show 𝒮.Le Eq (Tree.fs 𝔸 (𝒮.join2 s.2.1 (Tree.fs 𝔸 (𝒮.join2 s.1.2.1 s.1.1.2.1)).1)).1
    (Tree.fs 𝔸 (𝒮.join2 q.2.1 q.1.2.1)).1
  rw [(proof_finSupp_join2 s.1.2.2 s.1.1.2.2).fs_val, (proof_finSupp_join2 q.2.2 q.1.2.2).fs_val,
    (proof_finSupp_join2 s.2.2 (proof_finSupp_join2 s.1.2.2 s.1.1.2.2)).fs_val, ← e]
  exact (proof_join2_assoc_ge _ _ _).trans' (Le.proof_join2 hle (Le.refl _)) fun _ _ _ e e' => e.trans e'

end Assoc

theorem RLe.proof_safe [Nominal 𝔸 X] {I : Set W} {Q : Finset 𝔸 → Set (X × W)} (hQ : Monotone Q)
    {D : Finset 𝔸} {c c' : Tree S.R (X × Th 𝔸 S)} {h : W} (hsup : Supports (↑D : Set 𝔸) c)
    (hle : 𝒮.RLe c c') (hs : M.Safe I D c' h (spawnPost M I Q)) :
    M.Safe I D c h (spawnPost M I Q) := by
  refine Le.safe (monotone_spawnPost hQ) ?_ hsup hle hs
  rintro D ⟨x, T⟩ ⟨x', T'⟩ h hsx ⟨e, hT⟩ ⟨h₁, h₂, hj, hm, hsafe⟩
  have e' : x = x' := e
  subst e'
  have hT' : Supports (↑D : Set 𝔸) T.1 := fun π hπ =>
    congrArg Subtype.val ((supports_ret_pair hsx).2 π hπ)
  exact ⟨h₁, h₂, hj, hm, Le.safe monotone_thPost (fun _ _ _ _ _ _ hm => hm) hT' hT hsafe⟩

end Sched

end Machine

end SSA
