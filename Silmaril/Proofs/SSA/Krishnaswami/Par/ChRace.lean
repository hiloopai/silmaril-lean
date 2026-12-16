module

public import Silmaril.SSA.Krishnaswami.Par.ChRace.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChRace.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {U U' Z Z' Y : Type u} [Nominal 𝔸 U] [Nominal 𝔸 U']

theorem Sched.Reach.proof_finSupp {𝒮 : M.Sched} {t t' : Tree S.R U} (h : 𝒮.Reach t t')
    (ht : Tree.FinSupp 𝔸 t) : Tree.FinSupp 𝔸 t' := by
  induction h with
  | refl => exact ht
  | tail _ hs ih =>
    obtain ⟨s, hs'⟩ := ih
    obtain ⟨κ, rfl, rfl | rfl⟩ := hs
    · exact ⟨_, Tree.supports_node_sub hs' 𝒮.l⟩
    · exact ⟨_, Tree.supports_node_sub hs' 𝒮.r⟩

theorem _root_.SSA.Tree.FinSupp.proof_sub {a : S.Act} {κ : S.R a → Tree S.R U}
    (h : Tree.FinSupp 𝔸 (Tree.node a κ)) (b : S.R a) : Tree.FinSupp 𝔸 (κ b) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, Tree.supports_node_sub hs b⟩

theorem _root_.SSA.Tree.FinSupp.proof_fs_val {t : Tree S.R U} (h : Tree.FinSupp 𝔸 t) : (Tree.fs 𝔸 t).1 = t := by
  obtain ⟨s, hs⟩ := h
  exact Tree.fs_val hs

namespace Sched

variable {𝒮 : M.Sched}

theorem proof_raceL_node (a : S.Act) (κ : S.R a → Tree S.R U) (d : Tree S.R Z) :
    𝒮.raceL (Tree.node a κ) d = Tree.node a fun b => 𝒮.race (κ b) d := Tree.side_node _ _ _ _ _

theorem proof_raceR_node (t : Tree S.R U) (a : S.Act) (κ : S.R a → Tree S.R Z) :
    𝒮.raceR t (Tree.node a κ) = Tree.node a fun b => 𝒮.race t (κ b) := Tree.side_node _ _ _ _ _

theorem proof_raceL_bot (d : Tree S.R Z) : 𝒮.raceL (⊥ : Tree S.R U) d = ⊥ := Tree.side_bot _ _ _

theorem proof_raceR_bot (t : Tree S.R U) : 𝒮.raceR t (⊥ : Tree S.R Z) = ⊥ := Tree.side_bot _ _ _

theorem _root_.SSA.Tree.proof_bind_ne_ret {R : S.Act → Type u} {X Y : Type u} {t : Tree R X}
    (h : ∀ x, t ≠ Tree.ret x) (k : X → Tree R Y) (y : Y) : t.bind k ≠ Tree.ret y := by
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.bot_bind]
    exact Tree.bot_ne_ret _
  · exact (h x rfl).elim
  · rw [Tree.bind_node]
    exact fun e => Tree.ret_ne_node _ _ _ e.symm

theorem proof_race_ne_ret (t : Tree S.R U) {d : Tree S.R Z} (hd : ∀ z, d ≠ Tree.ret z)
    (p : Z × FsTree 𝔸 S U) : 𝒮.race t d ≠ Tree.ret p := by
  by_cases ht : ∃ u, t = Tree.ret u
  · obtain ⟨u, rfl⟩ := ht
    rw [race_ret_left]
    exact Tree.proof_bind_ne_ret hd _ _
  · rw [𝒮.race_eq (fun u e => ht ⟨u, e⟩) hd]
    exact fun e => Tree.ret_ne_node _ _ _ e.symm

theorem proof_race_eq_ret {t : Tree S.R U} {d : Tree S.R Z} {p : Z × FsTree 𝔸 S U}
    (h : 𝒮.race t d = Tree.ret p) : d = Tree.ret p.1 ∧ p = (p.1, Tree.fs 𝔸 t) := by
  by_cases hd : ∃ z, d = Tree.ret z
  · obtain ⟨z, rfl⟩ := hd
    rw [race_ret] at h
    obtain rfl := Tree.ret_inj h
    exact ⟨rfl, rfl⟩
  · exact (proof_race_ne_ret t (fun z e => hd ⟨z, e⟩) p h).elim

theorem ChStep.proof_of_race {t : Tree S.R U} {d : Tree S.R Z} {T T' : Tree S.R (Z × FsTree 𝔸 S U)}
    (hf : 𝒮.RForm t d T) (hs : 𝒮.ChStep T T') :
    (∀ z, d ≠ Tree.ret z) ∧ ∃ t' d', 𝒮.Reach t t' ∧ 𝒮.Reach d d' ∧ 𝒮.RForm t' d' T' := by
  rcases hf with rfl | ⟨h₁, h₂, rfl | rfl⟩
  · by_cases hd : ∃ z, d = Tree.ret z
    · obtain ⟨z, rfl⟩ := hd
      rw [race_ret] at hs
      exact (hs.not_noCh (noCh_ret _)).elim
    · have hd' : ∀ z, d ≠ Tree.ret z := fun z e => hd ⟨z, e⟩
      refine ⟨hd', ?_⟩
      by_cases ht : ∃ u, t = Tree.ret u
      · obtain ⟨u, rfl⟩ := ht
        rw [race_ret_left] at hs
        rcases hs.of_bind with ⟨d', hs', rfl⟩ | ⟨z, rfl, -⟩
        · exact ⟨_, d', Reach.refl _, hs'.reach, Or.inl (𝒮.race_ret_left u d').symm⟩
        · exact (hd' z rfl).elim
      · have ht' : ∀ u, t ≠ Tree.ret u := fun u e => ht ⟨u, e⟩
        rw [𝒮.race_eq ht' hd'] at hs
        rcases hs.inv with rfl | rfl
        · exact ⟨t, d, Reach.refl _, Reach.refl _, Or.inr ⟨ht', hd', Or.inl (ite_eq_left rfl)⟩⟩
        · exact ⟨t, d, Reach.refl _, Reach.refl _,
            Or.inr ⟨ht', hd', Or.inr (ite_eq_right fun e => 𝒮.ne e.symm)⟩⟩
  · refine ⟨h₂, ?_⟩
    rcases Tree.cases t with rfl | ⟨u, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [proof_raceL_bot] at hs
      exact (hs.not_noCh noCh_bot).elim
    · exact (h₁ u rfl).elim
    · rw [proof_raceL_node] at hs
      obtain ⟨κ', e, hs⟩ := hs
      obtain rfl := Tree.node_act_inj e
      obtain rfl := Tree.node_inj e
      rcases hs with rfl | rfl
      · exact ⟨κ 𝒮.l, d, reach_l κ, Reach.refl _, Or.inl rfl⟩
      · exact ⟨κ 𝒮.r, d, reach_r κ, Reach.refl _, Or.inl rfl⟩
  · refine ⟨h₂, ?_⟩
    rcases Tree.cases d with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [proof_raceR_bot] at hs
      exact (hs.not_noCh noCh_bot).elim
    · exact (h₂ z rfl).elim
    · rw [proof_raceR_node] at hs
      obtain ⟨κ', e, hs⟩ := hs
      obtain rfl := Tree.node_act_inj e
      obtain rfl := Tree.node_inj e
      rcases hs with rfl | rfl
      · exact ⟨t, κ 𝒮.l, Reach.refl _, reach_l κ, Or.inl rfl⟩
      · exact ⟨t, κ 𝒮.r, Reach.refl _, reach_r κ, Or.inl rfl⟩

theorem Reach.proof_of_rform {t : Tree S.R U} {d : Tree S.R Z} {T T' : Tree S.R (Z × FsTree 𝔸 S U)}
    (hr : 𝒮.Reach T T') (hf : 𝒮.RForm t d T) :
    ∃ t' d', 𝒮.Reach t t' ∧ 𝒮.Reach d d' ∧ 𝒮.RForm t' d' T' := by
  induction hr with
  | refl => exact ⟨t, d, Reach.refl _, Reach.refl _, hf⟩
  | tail _ hs ih =>
    obtain ⟨t₁, d₁, hr₁, hr₂, hf'⟩ := ih
    obtain ⟨-, t₂, d₂, hr₁', hr₂', hf''⟩ := hs.proof_of_race hf'
    exact ⟨t₂, d₂, hr₁.trans hr₁', hr₂.trans hr₂', hf''⟩

theorem Reach.proof_of_race {t : Tree S.R U} {d : Tree S.R Z} {T' : Tree S.R (Z × FsTree 𝔸 S U)}
    (hr : 𝒮.Reach (𝒮.race t d) T') :
    ∃ t' d', 𝒮.Reach t t' ∧ 𝒮.Reach d d' ∧ 𝒮.RForm t' d' T' := hr.proof_of_rform (Or.inl rfl)

theorem ChStep.proof_race_left {t t' : Tree S.R U} (hs : 𝒮.ChStep t t') {d : Tree S.R Z}
    (hd : ∀ z, d ≠ Tree.ret z) : 𝒮.Reach (𝒮.race t d) (𝒮.race t' d) := by
  have ht := hs.ne_ret
  obtain ⟨κ, rfl, hs⟩ := hs
  rw [𝒮.race_eq ht hd]
  refine Reach.head (chStep_l _) ?_
  rw [ite_eq_left rfl, proof_raceL_node]
  rcases hs with rfl | rfl
  · exact reach_l _
  · exact reach_r _

theorem ChStep.proof_race_right (t : Tree S.R U) {d d' : Tree S.R Z} (hs : 𝒮.ChStep d d') :
    𝒮.Reach (𝒮.race t d) (𝒮.race t d') := by
  by_cases ht : ∃ u, t = Tree.ret u
  · obtain ⟨u, rfl⟩ := ht
    rw [race_ret_left, race_ret_left]
    exact (hs.bind _).reach
  · have hd := hs.ne_ret
    obtain ⟨κ, rfl, hs⟩ := hs
    rw [𝒮.race_eq (fun u e => ht ⟨u, e⟩) hd]
    refine Reach.head (chStep_r _) ?_
    rw [ite_eq_right fun e => 𝒮.ne e.symm, proof_raceR_node]
    rcases hs with rfl | rfl
    · exact reach_l _
    · exact reach_r _

theorem Reach.proof_race_right (t : Tree S.R U) {d d' : Tree S.R Z} (h : 𝒮.Reach d d') :
    𝒮.Reach (𝒮.race t d) (𝒮.race t d') := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact ih.trans (hs.proof_race_right t)

theorem Reach.proof_race {t t' : Tree S.R U} {d d' : Tree S.R Z} (h₁ : 𝒮.Reach t t')
    (h₂ : 𝒮.Reach d d') (hd : ∀ z, d ≠ Tree.ret z) :
    𝒮.Reach (𝒮.race t d) (𝒮.race t' d') := by
  have hl : 𝒮.Reach (𝒮.race t d) (𝒮.race t' d) := by
    induction h₁ with
    | refl => exact Reach.refl _
    | tail _ hs ih => exact ih.trans (hs.proof_race_left hd)
  exact hl.trans (h₂.proof_race_right t')

theorem proof_reach_raceL {t : Tree S.R U} {d : Tree S.R Z} (ht : ∀ u, t ≠ Tree.ret u)
    (hd : ∀ z, d ≠ Tree.ret z) : 𝒮.Reach (𝒮.race t d) (𝒮.raceL t d) := by
  rw [𝒮.race_eq ht hd]
  refine Reach.head (chStep_l _) ?_
  rw [ite_eq_left rfl]
  exact Reach.refl _

theorem proof_reach_raceR {t : Tree S.R U} {d : Tree S.R Z} (ht : ∀ u, t ≠ Tree.ret u)
    (hd : ∀ z, d ≠ Tree.ret z) : 𝒮.Reach (𝒮.race t d) (𝒮.raceR t d) := by
  rw [𝒮.race_eq ht hd]
  refine Reach.head (chStep_r _) ?_
  rw [ite_eq_right fun e => 𝒮.ne e.symm]
  exact Reach.refl _

theorem RForm.proof_reach {t : Tree S.R U} {d : Tree S.R Z} {T : Tree S.R (Z × FsTree 𝔸 S U)}
    (hf : 𝒮.RForm t d T) : 𝒮.Reach (𝒮.race t d) T := by
  rcases hf with rfl | ⟨h₁, h₂, rfl | rfl⟩
  · exact Reach.refl _
  · exact proof_reach_raceL h₁ h₂
  · exact proof_reach_raceR h₁ h₂

theorem proof_head_race_end {t t' : Tree S.R U} {d : Tree S.R Z} {z : Z} (h₁ : 𝒮.Reach t t')
    (h₂ : 𝒮.Reach d (Tree.ret z)) (hd : ∀ z, d ≠ Tree.ret z) :
    𝒮.Head (𝒮.race t d) (Tree.ret (z, Tree.fs 𝔸 t')) := by
  have := h₁.proof_race h₂ hd
  rw [race_ret] at this
  exact this.head_ret

theorem proof_head_race_left {t : Tree S.R U} {d d' : Tree S.R Z} {a : S.Act}
    {κ : S.R a → Tree S.R U} (h₁ : 𝒮.Head t (Tree.node a κ)) (h₂ : 𝒮.Reach d d')
    (hd' : ∀ z, d' ≠ Tree.ret z) :
    𝒮.Head (𝒮.race t d) (Tree.node a fun b => 𝒮.race (κ b) d') := by
  refine ⟨(h₁.1.proof_race h₂ (h₂.ne_ret hd')).trans ?_, noCh_node h₁.2.act_ne _⟩
  have := proof_reach_raceL (𝒮 := 𝒮) (t := Tree.node a κ) (d := d')
    (fun u e => Tree.ret_ne_node _ _ _ e.symm) hd'
  rwa [proof_raceL_node] at this

theorem proof_head_race_right {t t' : Tree S.R U} {d : Tree S.R Z} {a : S.Act}
    {κ : S.R a → Tree S.R Z} (h₁ : 𝒮.Reach t t') (h₂ : 𝒮.Head d (Tree.node a κ)) :
    𝒮.Head (𝒮.race t d) (Tree.node a fun b => 𝒮.race t' (κ b)) := by
  have hn : ∀ z, (Tree.node a κ : Tree S.R Z) ≠ Tree.ret z :=
    fun z e => Tree.ret_ne_node _ _ _ e.symm
  refine ⟨(h₁.proof_race h₂.1 (h₂.1.ne_ret hn)).trans ?_, noCh_node h₂.2.act_ne _⟩
  by_cases hu : ∃ u, t' = Tree.ret u
  · obtain ⟨u, rfl⟩ := hu
    rw [race_ret_left, Tree.bind_node]
    have : (fun b => 𝒮.race (Tree.ret u : Tree S.R U) (κ b)) =
        fun b => (κ b).bind fun z => Tree.ret (z, Tree.fs 𝔸 (Tree.ret u : Tree S.R U)) :=
      funext fun b => race_ret_left _ _ _
    rw [this]
    exact Reach.refl _
  · have := proof_reach_raceR (𝒮 := 𝒮) (t := t') (d := Tree.node a κ) (fun u e => hu ⟨u, e⟩) hn
    rwa [proof_raceR_node] at this

theorem proof_head_race_bot_left {t : Tree S.R U} (h₁ : 𝒮.Reach t ⊥) {d : Tree S.R Z}
    (hd : ∀ z, d ≠ Tree.ret z) : 𝒮.Head (𝒮.race t d) ⊥ := by
  refine ⟨(h₁.proof_race (Reach.refl d) hd).trans ?_, noCh_bot⟩
  have := proof_reach_raceL (𝒮 := 𝒮) (t := (⊥ : Tree S.R U)) (d := d)
    (fun u e => Tree.bot_ne_ret _ e) hd
  rwa [proof_raceL_bot] at this

theorem proof_head_race_bot_right (t : Tree S.R U) {d : Tree S.R Z} (h₂ : 𝒮.Reach d ⊥) :
    𝒮.Head (𝒮.race t d) ⊥ := by
  refine ⟨(h₂.proof_race_right t).trans ?_, noCh_bot⟩
  by_cases hu : ∃ u, t = Tree.ret u
  · obtain ⟨u, rfl⟩ := hu
    rw [race_ret_left, Tree.bot_bind]
    exact Reach.refl _
  · have := proof_reach_raceR (𝒮 := 𝒮) (t := t) (d := (⊥ : Tree S.R Z)) (fun u e => hu ⟨u, e⟩)
      fun z e => Tree.bot_ne_ret _ e
    rwa [proof_raceR_bot] at this

theorem Head.proof_of_race {t : Tree S.R U} {d : Tree S.R Z} {h : Tree S.R (Z × FsTree 𝔸 S U)}
    (hh : 𝒮.Head (𝒮.race t d) h) :
    (∃ z, d = Tree.ret z ∧ h = Tree.ret (z, Tree.fs 𝔸 t)) ∨
      ((∀ z, d ≠ Tree.ret z) ∧
        ((∃ z t', 𝒮.Reach t t' ∧ 𝒮.Reach d (Tree.ret z) ∧ h = Tree.ret (z, Tree.fs 𝔸 t')) ∨
        (∃ (a : S.Act) (κ : S.R a → Tree S.R U) (d' : Tree S.R Z), 𝒮.Head t (Tree.node a κ) ∧
          𝒮.Reach d d' ∧ (∀ z, d' ≠ Tree.ret z) ∧ h = Tree.node a fun b => 𝒮.race (κ b) d') ∨
        (∃ (a : S.Act) (κ : S.R a → Tree S.R Z) (t' : Tree S.R U), 𝒮.Reach t t' ∧
          𝒮.Head d (Tree.node a κ) ∧ h = Tree.node a fun b => 𝒮.race t' (κ b)) ∨
        (h = ⊥ ∧ (𝒮.Reach t ⊥ ∨ 𝒮.Reach d ⊥)))) := by
  by_cases hd : ∃ z, d = Tree.ret z
  · obtain ⟨z, rfl⟩ := hd
    have := hh.1
    rw [race_ret] at this
    exact Or.inl ⟨z, rfl, this.ret_eq⟩
  · have hd' : ∀ z, d ≠ Tree.ret z := fun z e => hd ⟨z, e⟩
    refine Or.inr ⟨hd', ?_⟩
    obtain ⟨t', d', hr₁, hr₂, hf⟩ := hh.1.proof_of_race
    have hn := hh.2
    rcases hf with rfl | ⟨h₁, h₂, rfl | rfl⟩
    · by_cases hz : ∃ z, d' = Tree.ret z
      · obtain ⟨z, rfl⟩ := hz
        exact Or.inl ⟨z, t', hr₁, hr₂, race_ret _ _ _⟩
      · have hd'' : ∀ z, d' ≠ Tree.ret z := fun z e => hz ⟨z, e⟩
        by_cases hu : ∃ u, t' = Tree.ret u
        · obtain ⟨u, rfl⟩ := hu
          rw [race_ret_left] at hn ⊢
          rcases hn.of_bind.cases with rfl | ⟨z, rfl⟩ | ⟨a, κ, ha, rfl⟩
          · exact Or.inr (Or.inr (Or.inr ⟨Tree.bot_bind _, Or.inr hr₂⟩))
          · exact (hd'' z rfl).elim
          · refine Or.inr (Or.inr (Or.inl ⟨a, κ, _, hr₁, ⟨hr₂, noCh_node ha κ⟩, ?_⟩))
            rw [Tree.bind_node]
            congr 1
            funext b
            rw [race_ret_left]
        · exact (hn _ (𝒮.race_eq (fun u e => hu ⟨u, e⟩) hd'')).elim
    · rcases Tree.cases t' with rfl | ⟨u, rfl⟩ | ⟨a, κ, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨proof_raceL_bot _, Or.inl hr₁⟩))
      · exact (h₁ u rfl).elim
      · rw [proof_raceL_node] at hn ⊢
        exact Or.inr (Or.inl ⟨a, κ, d', ⟨hr₁, noCh_node hn.act_ne κ⟩, hr₂, h₂, rfl⟩)
    · rcases Tree.cases d' with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨proof_raceR_bot _, Or.inr hr₂⟩))
      · exact (h₂ z rfl).elim
      · rw [proof_raceR_node] at hn ⊢
        exact Or.inr (Or.inr (Or.inl ⟨a, κ, t', hr₁, ⟨hr₂, noCh_node hn.act_ne κ⟩, rfl⟩))

theorem Le.proof_race {σ : U → U' → Prop} {ρ : Z → Z' → Prop} {t : Tree S.R U} {t' : Tree S.R U'}
    {d : Tree S.R Z} {d' : Tree S.R Z'} (ht : Tree.FinSupp 𝔸 t) (ht' : Tree.FinSupp 𝔸 t')
    (h₁ : 𝒮.Le σ t t') (h₂ : 𝒮.Le ρ d d') :
    𝒮.Le (fun p p' => ρ p.1 p'.1 ∧ 𝒮.Le σ p.2.1 p'.2.1) (𝒮.race t d) (𝒮.race t' d') := by
  refine Le.coind (fun u u' => ∃ t t' d d', Tree.FinSupp 𝔸 t ∧ Tree.FinSupp 𝔸 t' ∧
    𝒮.Le σ t t' ∧ 𝒮.Le ρ d d' ∧ u = 𝒮.race t d ∧ u' = 𝒮.race t' d')
    ⟨t, t', d, d', ht, ht', h₁, h₂, rfl, rfl⟩ ?_
  rintro u u' ⟨t, t', d, d', ht, ht', h₁, h₂, rfl, rfl⟩
  have hend : ∀ z, d = Tree.ret z → ∃ p', 𝒮.race t' d' = Tree.ret p' ∧
      ρ z p'.1 ∧ 𝒮.Le σ (Tree.fs 𝔸 t).1 p'.2.1 := by
    rintro z rfl
    obtain ⟨z', rfl, hz⟩ := h₂.ret_inv
    refine ⟨_, race_ret _ _ _, hz, ?_⟩
    show 𝒮.Le σ (Tree.fs 𝔸 t).1 (Tree.fs 𝔸 t').1
    rw [ht.proof_fs_val, ht'.proof_fs_val]
    exact h₁
  refine ⟨fun p e => ?_, fun p' e => ?_, fun h hh => ?_⟩
  · obtain ⟨hd, hp⟩ := proof_race_eq_ret e
    obtain ⟨p', e', hz, hle⟩ := hend _ hd
    refine ⟨p', e', hz, ?_⟩
    rw [hp]
    exact hle
  · obtain ⟨hd', -⟩ := proof_race_eq_ret e
    rw [hd'] at h₂
    obtain ⟨z, rfl⟩ := h₂.ret_inv_right
    exact ⟨_, race_ret _ _ _⟩
  · rcases hh.proof_of_race with ⟨z, rfl, rfl⟩ | ⟨hd, hcase⟩
    · obtain ⟨p', e', hz, hle⟩ := hend z rfl
      rw [e']
      exact ⟨_, head_ret _, .ret ⟨hz, hle⟩⟩
    · have hd' := h₂.ne_ret hd
      rcases hcase with ⟨z, t₁, hr₁, hr₂, rfl⟩ | ⟨a, κ, d₁, hc₁, hr₂, hd₁, rfl⟩ |
        ⟨a, κ, t₁, hr₁, hc₂, rfl⟩ | ⟨rfl, hb | hb⟩
      · obtain ⟨t₁', hr₁', hle⟩ := h₁.reach_left hr₁
        obtain ⟨h', hh', hm⟩ := h₂.head hr₂.head_ret
        obtain ⟨z', rfl, hz⟩ := hm.ret_left
        refine ⟨_, proof_head_race_end hr₁' hh'.1 hd', .ret ⟨hz, ?_⟩⟩
        show 𝒮.Le σ (Tree.fs 𝔸 t₁).1 (Tree.fs 𝔸 t₁').1
        rw [(hr₁.proof_finSupp ht).proof_fs_val, (hr₁'.proof_finSupp ht').proof_fs_val]
        exact hle
      · obtain ⟨h', hh', hm⟩ := h₁.head hc₁
        obtain ⟨κ', rfl, hκ⟩ := hm.node_left
        obtain ⟨d₁', hr₂', hle⟩ := h₂.reach_left hr₂
        exact ⟨_, proof_head_race_left hh' hr₂' (hle.ne_ret hd₁), .node a fun b =>
          Or.inl ⟨_, _, _, _, (hc₁.1.proof_finSupp ht).proof_sub b, (hh'.1.proof_finSupp ht').proof_sub b, hκ b, hle,
            rfl, rfl⟩⟩
      · obtain ⟨t₁', hr₁', hle⟩ := h₁.reach_left hr₁
        obtain ⟨h', hh', hm⟩ := h₂.head hc₂
        obtain ⟨κ', rfl, hκ⟩ := hm.node_left
        exact ⟨_, proof_head_race_right hr₁' hh', .node a fun b =>
          Or.inl ⟨_, _, _, _, hr₁.proof_finSupp ht, hr₁'.proof_finSupp ht', hle, hκ b, rfl, rfl⟩⟩
      · obtain ⟨h', hh', hm⟩ := h₁.head hb.head_bot
        obtain rfl := hm.bot_left
        exact ⟨_, proof_head_race_bot_left hh'.1 hd', .bot⟩
      · obtain ⟨h', hh', hm⟩ := h₂.head hb.head_bot
        obtain rfl := hm.bot_left
        exact ⟨_, proof_head_race_bot_right t' hh'.1, .bot⟩

theorem proof_race_bind {t : Tree S.R U} (ht : Tree.FinSupp 𝔸 t) (d : Tree S.R Z)
    (f : Z → Tree S.R Y) :
    𝒮.race t (d.bind f) = (𝒮.race t d).bind fun r => 𝒮.race r.2.1 (f r.1) := by
  let g : Z × FsTree 𝔸 S U → Tree S.R (Y × FsTree 𝔸 S U) := fun r => 𝒮.race r.2.1 (f r.1)
  refine Tree.eq_of_bisim (fun T T' => ∃ (t : Tree S.R U) (d : Tree S.R Z), Tree.FinSupp 𝔸 t ∧
    ((T = 𝒮.race t (d.bind f) ∧ T' = (𝒮.race t d).bind g) ∨
      ((∀ u, t ≠ Tree.ret u) ∧ (∀ z, d ≠ Tree.ret z) ∧
        ((T = 𝒮.raceL t (d.bind f) ∧ T' = (𝒮.raceL t d).bind g) ∨
          (T = 𝒮.raceR t (d.bind f) ∧ T' = (𝒮.raceR t d).bind g))))) ?_
    ⟨t, d, ht, Or.inl ⟨rfl, rfl⟩⟩
  rintro T T' ⟨t, d, ht, ⟨rfl, rfl⟩ | ⟨ht', hd', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
  · by_cases hu : ∃ u, t = Tree.ret u
    · -- the thread has ended
      obtain ⟨u, rfl⟩ := hu
      left
      rw [race_ret_left, race_ret_left, Tree.bind_assoc, Tree.bind_assoc]
      congr 1
      funext z
      rw [Tree.ret_bind]
      show _ = 𝒮.race (Tree.fs 𝔸 (Tree.ret u)).1 (f z)
      rw [ht.proof_fs_val, race_ret_left]
    · have ht' : ∀ u, t ≠ Tree.ret u := fun u e => hu ⟨u, e⟩
      by_cases hz : ∃ z, d = Tree.ret z
      · -- the main tree has ended
        obtain ⟨z, rfl⟩ := hz
        left
        rw [Tree.ret_bind, race_ret, Tree.ret_bind]
        show _ = 𝒮.race (Tree.fs 𝔸 t).1 (f z)
        rw [ht.proof_fs_val]
      · have hd' : ∀ z, d ≠ Tree.ret z := fun z e => hz ⟨z, e⟩
        right; right; right
        rw [𝒮.race_eq ht' (Tree.proof_bind_ne_ret hd' f), 𝒮.race_eq ht' hd', Tree.bind_node]
        refine ⟨_, _, _, rfl, rfl, fun b => ⟨t, d, ht, Or.inr ⟨ht', hd', ?_⟩⟩⟩
        by_cases hb : b = 𝒮.l
        · rw [ite_eq_left hb, ite_eq_left hb]
          exact Or.inl ⟨rfl, rfl⟩
        · rw [ite_eq_right hb, ite_eq_right hb]
          exact Or.inr ⟨rfl, rfl⟩
  · rcases Tree.cases t with rfl | ⟨u, rfl⟩ | ⟨a, κ, rfl⟩
    · right; left
      rw [proof_raceL_bot, proof_raceL_bot, Tree.bot_bind]
      exact ⟨rfl, rfl⟩
    · exact (ht' u rfl).elim
    · right; right; right
      rw [proof_raceL_node, proof_raceL_node, Tree.bind_node]
      exact ⟨_, _, _, rfl, rfl, fun b => ⟨κ b, d, ht.proof_sub b, Or.inl ⟨rfl, rfl⟩⟩⟩
  · rcases Tree.cases d with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · right; left
      rw [Tree.bot_bind, proof_raceR_bot, proof_raceR_bot, Tree.bot_bind]
      exact ⟨rfl, rfl⟩
    · exact (hd' z rfl).elim
    · right; right; right
      rw [Tree.bind_node, proof_raceR_node, proof_raceR_node, Tree.bind_node]
      exact ⟨_, _, _, rfl, rfl, fun b => ⟨t, κ b, ht, Or.inl ⟨rfl, rfl⟩⟩⟩

end Sched

end Machine

end SSA
