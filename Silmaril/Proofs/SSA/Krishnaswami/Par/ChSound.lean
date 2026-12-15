module

public import Silmaril.SSA.Krishnaswami.Par.ChSim.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChSound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X']

namespace Sched

variable {𝒮 : M.Sched}

theorem ChStep.proof_supports {s : Set 𝔸} {t t' : Tree S.R X} (hs : Supports s t)
    (h : 𝒮.ChStep t t') : Supports s t' := by
  obtain ⟨κ, rfl, h⟩ := h
  intro π hπ
  have hc := hs π hπ
  have key : ∀ b : S.R 𝒮.ch, π • κ b = κ b := fun b => by
    have := Tree.smul_sub_of_fixes π (Tree.node 𝒮.ch κ) 𝒮.ch b hc (𝒮.fix_ch π) (𝒮.fix_res π b)
    rwa [Tree.node_sub] at this
  rcases h with rfl | rfl <;> exact key _

theorem Reach.proof_supports {s : Set 𝔸} {t t' : Tree S.R X} (hr : 𝒮.Reach t t')
    (hs : Supports s t) : Supports s t' := by
  induction hr with
  | refl => exact hs
  | tail _ h ih => exact h.proof_supports ih

theorem proof_supp_res_subset (𝒮 : M.Sched) (b : S.Ret 𝒮.ch.kind) (w : W) :
    supp (𝔸 := 𝔸) (b, w) ⊆ supp w := by
  rw [supp_prod]
  have hb : supp (𝔸 := 𝔸) b ⊆ (∅ : Finset 𝔸) := supp_subset fun π _ => 𝒮.fix_res π b
  exact Finset.union_subset (hb.trans (Finset.empty_subset _)) (Finset.Subset.refl _)

theorem ChStep.proof_stepN {s : Finset 𝔸} {t t' : Tree S.R X} (hs : Supports (↑s : Set 𝔸) t)
    (h : 𝒮.ChStep t t') (w : W) : ∃ N, M.StepN t w ∅ N t' w ∧ N ⊆ supp w := by
  obtain ⟨κ, rfl, h⟩ := h
  rcases h with rfl | rfl
  · exact ⟨_, ⟨𝒮.ch, κ, _, 𝒮.l, rfl, 𝒮.step_eq w, Or.inl rfl, Finset.empty_subset _,
      ⟨s, hs, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl, rfl⟩,
      𝒮.proof_supp_res_subset _ w⟩
  · exact ⟨_, ⟨𝒮.ch, κ, _, 𝒮.r, rfl, 𝒮.step_eq w, Or.inr rfl, Finset.empty_subset _,
      ⟨s, hs, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl, rfl⟩,
      𝒮.proof_supp_res_subset _ w⟩

omit [Nominal 𝔸 X] in
theorem proof_chStep_of_mem {κ : S.R 𝒮.ch → Tree S.R X} {w w' : W}
    {O : Set (Res 𝔸 (S.Ret 𝒮.ch.kind × W))} {B : Finset 𝔸} {b : S.Ret 𝒮.ch.kind}
    (hstep : M.step 𝒮.ch w = some O) (hmem : Res.mk B (b, w') ∈ O) (hsub : B ⊆ supp (b, w')) :
    B = ∅ ∧ w' = w ∧ 𝒮.ChStep (Tree.node 𝒮.ch κ) (κ b) := by
  obtain ⟨rfl, rfl, hb⟩ := 𝒮.mem_inv hstep hmem hsub
  refine ⟨rfl, rfl, ?_⟩
  rcases hb with rfl | rfl
  · exact chStep_l κ
  · exact chStep_r κ

end Sched

theorem ExitsAv.proof_of_reach {𝒮 : M.Sched} {t t' : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (hr : 𝒮.Reach t t') : ∀ {D : Finset 𝔸}, Supports (↑D : Set 𝔸) t →
      M.ExitsAv (D ∪ supp w) t' w B x w' → M.ExitsAv D t w B x w' := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ h => h.mono Finset.subset_union_left
  | head hs _ ih =>
    intro D hsup h
    obtain ⟨N, hN, hsub⟩ := hs.proof_stepN hsup w
    have h1 : M.ExitsAv (D ∪ supp w ∪ N) _ w B x w' :=
      ih (supports_mono (Finset.subset_union_left.trans Finset.subset_union_left)
        (hs.proof_supports hsup))
        (h.mono (Finset.union_subset (Finset.union_subset (Finset.Subset.refl _)
          (hsub.trans Finset.subset_union_right)) Finset.subset_union_right))
    have := ExitsAv.step hN (Finset.disjoint_empty_left D) h1
    rwa [Finset.empty_union] at this

namespace Sched

variable {𝒮 : M.Sched} {ρ : X → X' → Prop}

theorem Le.proof_exitsAv {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsAv D c w B x w') : ∀ {c' : Tree S.R X'}, 𝒮.Le ρ c c' →
      Supports (↑D : Set 𝔸) c' → ∃ x', ρ x x' ∧ M.ExitsAv D c' w B x' w' := by
  induction h with
  | ret D x w =>
    intro c' hle _
    obtain ⟨x', rfl, hx⟩ := hle.ret_inv
    exact ⟨x', hx, ExitsAv.ret D x' w⟩
  | @step D c c₁ w w₁ w'' B N B' x hs hd _ ih =>
    intro c' hle hsup
    obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdis, rfl, rfl⟩ := hs
    by_cases ha : a = 𝒮.ch
    · subst ha
      obtain ⟨rfl, rfl, hcs⟩ := proof_chStep_of_mem (κ := κ) hstep hmem hsub
      obtain ⟨c₁', hr, hle'⟩ := hle.reach_left hcs.reach
      obtain ⟨x', hx, hex⟩ := ih hle'
        (supports_mono (Finset.subset_union_left.trans Finset.subset_union_left)
          (hr.proof_supports hsup))
      refine ⟨x', hx, ?_⟩
      rw [Finset.empty_union]
      exact ExitsAv.proof_of_reach hr hsup (hex.mono Finset.subset_union_left)
    · obtain ⟨h', hh', hm⟩ := hle.head (noCh_node ha κ).head
      obtain ⟨κ', rfl, hκ⟩ := hm.node_left
      have hsup' := hh'.1.proof_supports hsup
      have hst : M.StepN (Tree.node a κ') w B (supp (b, w₁)) (κ' b) w₁ :=
        ⟨a, κ', O, b, rfl, hstep, hmem, hsub, ⟨D, hsup', hd⟩, hdis, rfl, rfl⟩
      obtain ⟨x', hx, hex⟩ := ih (hκ b)
        (supports_mono (Finset.union_subset_union_left Finset.subset_union_left)
          (hst.supports hsup'))
      refine ⟨x', hx, ExitsAv.proof_of_reach hh'.1 hsup
        (ExitsAv.step hst (Finset.disjoint_union_right.2 ⟨hd, hdis⟩) (hex.mono ?_))⟩
      intro e
      simp only [Finset.mem_union]
      tauto

theorem Le.proof_exits (hE : M.Equivariant) {D : Finset 𝔸} {c : Tree S.R X} {c' : Tree S.R X'}
    (hsup : Supports (↑D : Set 𝔸) c') (hle : 𝒮.Le ρ c c') {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.Exits c w B x w') :
    ∃ B₁ x₁ w₁ x₁', Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) ∧ ρ x₁ x₁' ∧
      M.Exits c' w B₁ x₁' w₁ := by
  obtain ⟨B₁, x₁, w₁, hav, e⟩ := h.avoiding hE D
  obtain ⟨x₁', hx, hav'⟩ := hle.proof_exitsAv hav hsup
  exact ⟨B₁, x₁, w₁, x₁', e, hx, hav'.exits⟩

end Sched

theorem ReachesAv.proof_mono {D D' : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    (h : M.ReachesAv D c w c' w') (hD : D' ⊆ D) : M.ReachesAv D' c w c' w' := by
  induction h generalizing D' with
  | refl D c w => exact ReachesAv.refl D' c w
  | step hs hd _ ih =>
    exact ReachesAv.step hs (hd.mono_right hD)
      (ih (Finset.union_subset_union_left (Finset.union_subset_union_left hD)))

theorem ReachesAv.proof_of_reach {𝒮 : M.Sched} {t t' c₂ : Tree S.R X} {w w₂ : W}
    (hr : 𝒮.Reach t t') : ∀ {D : Finset 𝔸}, Supports (↑D : Set 𝔸) t →
      M.ReachesAv (D ∪ supp w) t' w c₂ w₂ → M.ReachesAv D t w c₂ w₂ := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ h => h.proof_mono Finset.subset_union_left
  | head hs _ ih =>
    intro D hsup h
    obtain ⟨N, hN, hsub⟩ := hs.proof_stepN hsup w
    have h1 : M.ReachesAv (D ∪ supp w ∪ N) _ w c₂ w₂ :=
      ih (supports_mono (Finset.subset_union_left.trans Finset.subset_union_left)
        (hs.proof_supports hsup))
        (h.proof_mono (Finset.union_subset (Finset.union_subset (Finset.Subset.refl _)
          (hsub.trans Finset.subset_union_right)) Finset.subset_union_right))
    exact ReachesAv.step hN (Finset.disjoint_empty_left D) h1

namespace Sched

variable {𝒮 : M.Sched} {ρ : X → X' → Prop}

theorem Le.proof_reachesAv_node {D : Finset 𝔸} {c c₂ : Tree S.R X} {w w₂ : W}
    (h : M.ReachesAv D c w c₂ w₂) : ∀ {c' : Tree S.R X'}, 𝒮.Le ρ c c' →
      Supports (↑D : Set 𝔸) c' → ∀ {a : S.Act} {κ : S.R a → Tree S.R X}, c₂ = Tree.node a κ →
        a ≠ 𝒮.ch → ∃ κ' : S.R a → Tree S.R X', M.ReachesAv D c' w (Tree.node a κ') w₂ := by
  induction h with
  | refl D c w =>
    intro c' hle hsup a κ e ha
    subst e
    obtain ⟨h', hh', hm⟩ := hle.head (noCh_node ha κ).head
    obtain ⟨κ', rfl, -⟩ := hm.node_left
    exact ⟨κ', ReachesAv.proof_of_reach hh'.1 hsup (ReachesAv.refl _ _ _)⟩
  | @step D c c₁ c₂ w w₁ w₂ B N hs hd _ ih =>
    intro c' hle hsup a₂ κ₂ e ha₂
    obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdis, rfl, rfl⟩ := hs
    by_cases ha : a = 𝒮.ch
    · subst ha
      obtain ⟨rfl, rfl, hcs⟩ := proof_chStep_of_mem (κ := κ) hstep hmem hsub
      obtain ⟨c₁', hr, hle'⟩ := hle.reach_left hcs.reach
      obtain ⟨κ', hre⟩ := ih hle'
        (supports_mono (Finset.subset_union_left.trans Finset.subset_union_left)
          (hr.proof_supports hsup)) e ha₂
      exact ⟨κ', ReachesAv.proof_of_reach hr hsup (hre.proof_mono Finset.subset_union_left)⟩
    · obtain ⟨h', hh', hm⟩ := hle.head (noCh_node ha κ).head
      obtain ⟨κ', rfl, hκ⟩ := hm.node_left
      have hsup' := hh'.1.proof_supports hsup
      have hst : M.StepN (Tree.node a κ') w B (supp (b, w₁)) (κ' b) w₁ :=
        ⟨a, κ', O, b, rfl, hstep, hmem, hsub, ⟨D, hsup', hd⟩, hdis, rfl, rfl⟩
      obtain ⟨κ'', hre⟩ := ih (hκ b)
        (supports_mono (Finset.union_subset_union_left Finset.subset_union_left)
          (hst.supports hsup')) e ha₂
      refine ⟨κ'', ReachesAv.proof_of_reach hh'.1 hsup
        (ReachesAv.step hst (Finset.disjoint_union_right.2 ⟨hd, hdis⟩) (hre.proof_mono ?_))⟩
      intro e
      simp only [Finset.mem_union]
      tauto

theorem Le.proof_faults (hE : M.Equivariant) {D : Finset 𝔸} {c : Tree S.R X} {c' : Tree S.R X'}
    (hsup : Supports (↑D : Set 𝔸) c') (hle : 𝒮.Le ρ c c') {w : W} (hf : M.Faults c w) :
    M.Faults c' w := by
  obtain ⟨c₂, w₂, a, κ, hr, rfl, hnone⟩ :=
    Halts.avoiding hE (P := fun a w => M.step a w = none) (fun π a w h => hE.fault π a w h)
      ((faults_iff_halts M _ _).1 hf) D
  have ha : a ≠ 𝒮.ch := by
    rintro rfl
    rw [𝒮.step_eq] at hnone
    cases hnone
  obtain ⟨κ', hr'⟩ := Le.proof_reachesAv_node hr hle hsup rfl ha
  exact ⟨_, _, a, κ', hr'.reaches, rfl, hnone⟩

end Sched

section Safe

variable {𝒮 : M.Sched} {I : Set W} {Q : Finset 𝔸 → Set (X × W)} {Q' : Finset 𝔸 → Set (X' × W)}

theorem Safe.proof_reach_aux (hQ : Monotone Q) {c c'' : Tree S.R X} (hr : 𝒮.Reach c c'') :
    ∀ {D : Finset 𝔸} {h s hs g w : W}, M.Safe I D c h Q → s ∈ I → Join h s hs → Join hs g w →
      ∃ h' s' hs', s' ∈ I ∧ Join h' s' hs' ∧ Join hs' g w ∧
        M.Safe I (D ∪ supp w) c'' h' Q := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro D h s hs g w hsafe hsI hj hg
    exact ⟨h, s, hs, hsI, hj, hg, hsafe.mono hQ Finset.subset_union_left⟩
  | head hcs _ ih =>
    intro D h s hs g w hsafe hsI hj hg
    obtain ⟨N, hN, hsub⟩ := hcs.proof_stepN hsafe.supports w
    obtain ⟨h₁, s₁, hs₁, hsI₁, hj₁, hg₁, hsafe₁⟩ :=
      (hsafe.unfold.2.2 s hs g w hsI hj hg).2 ∅ N _ w hN (Finset.disjoint_empty_left D)
    obtain ⟨h₂, s₂, hs₂, hsI₂, hj₂, hg₂, hsafe₂⟩ := ih hsafe₁ hsI₁ hj₁ hg₁
    exact ⟨h₂, s₂, hs₂, hsI₂, hj₂, hg₂, hsafe₂.mono hQ
      (Finset.union_subset (Finset.union_subset (Finset.Subset.refl _)
        (hsub.trans Finset.subset_union_right)) Finset.subset_union_right)⟩

theorem Safe.proof_reach {D : Finset 𝔸} {c c'' : Tree S.R X} {h s hs g w : W}
    (hsafe : M.Safe I D c h Q) (hQ : Monotone Q) (hsI : s ∈ I) (hj : Join h s hs)
    (hg : Join hs g w) (hr : 𝒮.Reach c c'') :
    ∃ h' s' hs', s' ∈ I ∧ Join h' s' hs' ∧ Join hs' g w ∧ M.Safe I (D ∪ supp w) c'' h' Q :=
  Safe.proof_reach_aux hQ hr hsafe hsI hj hg

namespace Sched

variable {ρ : X → X' → Prop}

theorem Le.proof_safe (hQ' : Monotone Q')
    (hQ : ∀ (D : Finset 𝔸) x x' h, Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X) → ρ x x' →
      (x', h) ∈ Q' D → (x, h) ∈ Q D) {D : Finset 𝔸}
    {c : Tree S.R X} {c' : Tree S.R X'} {h : W} (hsup : Supports (↑D : Set 𝔸) c)
    (hle : 𝒮.Le ρ c c') (hs : M.Safe I D c' h Q') : M.Safe I D c h Q := by
  refine ⟨fun D c h => Supports (↑D : Set 𝔸) c ∧ ∃ c' : Tree S.R X', 𝒮.Le ρ c c' ∧
    M.Safe I D c' h Q', ⟨hsup, c', hle, hs⟩, ?_⟩
  rintro D c h ⟨hsup, c', hle, hs⟩
  refine ⟨hsup, fun x e => ?_, fun s hs' g w hsI hj hg =>
    ⟨fun a κ e => ?_, fun B N c₁ w₁ hst hd => ?_⟩⟩
  · subst e
    obtain ⟨x', rfl, hx⟩ := hle.ret_inv
    exact hQ D x x' h hsup hx hs.ret_mem
  · subst e
    by_cases ha : a = 𝒮.ch
    · subst ha
      rw [𝒮.step_eq]
      exact Option.some_ne_none _
    · obtain ⟨h₀, hh₀, hm⟩ := hle.head (noCh_node ha κ).head
      obtain ⟨κ', rfl, -⟩ := hm.node_left
      obtain ⟨h₁, s₁, hs₁, hsI₁, hj₁, hg₁, hsafe⟩ := hs.proof_reach hQ' hsI hj hg hh₀.1
      exact (hsafe.unfold.2.2 s₁ hs₁ g w hsI₁ hj₁ hg₁).1 a κ' rfl
  · have hsup₁ : Supports (↑(D ∪ supp w ∪ N) : Set 𝔸) c₁ :=
      supports_mono (Finset.union_subset_union_left Finset.subset_union_left)
        (hst.supports hsup)
    obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdis, rfl, rfl⟩ := hst
    by_cases ha : a = 𝒮.ch
    · subst ha
      obtain ⟨rfl, rfl, hcs⟩ := proof_chStep_of_mem (κ := κ) hstep hmem hsub
      obtain ⟨c₁', hr, hle'⟩ := hle.reach_left hcs.reach
      obtain ⟨h₁, s₁, hs₁, hsI₁, hj₁, hg₁, hsafe⟩ := hs.proof_reach hQ' hsI hj hg hr
      exact ⟨h₁, s₁, hs₁, hsI₁, hj₁, hg₁, hsup₁, c₁', hle',
        hsafe.mono hQ' Finset.subset_union_left⟩
    · obtain ⟨h₀, hh₀, hm⟩ := hle.head (noCh_node ha κ).head
      obtain ⟨κ', rfl, hκ⟩ := hm.node_left
      obtain ⟨h₁, s₁, hs₁, hsI₁, hj₁, hg₁, hsafe⟩ := hs.proof_reach hQ' hsI hj hg hh₀.1
      have hdis' : Disjoint B (D ∪ supp w) := Finset.disjoint_union_right.2 ⟨hd, hdis⟩
      have hst' : M.StepN (Tree.node a κ') w B (supp (b, w₁)) (κ' b) w₁ :=
        ⟨a, κ', O, b, rfl, hstep, hmem, hsub, ⟨_, hsafe.supports, hdis'⟩, hdis, rfl, rfl⟩
      obtain ⟨h', s', hs'', hI', hj', hg', hr⟩ :=
        (hsafe.unfold.2.2 s₁ hs₁ g w hsI₁ hj₁ hg₁).2 B _ _ w₁ hst' hdis'
      refine ⟨h', s', hs'', hI', hj', hg', hsup₁, κ' b, hκ b, hr.mono hQ' ?_⟩
      intro e
      simp only [Finset.mem_union]
      tauto

end Sched

end Safe

namespace Sched

variable {𝒮 : M.Sched}

theorem Le.proof_triple (hE : M.Equivariant) {D : Finset 𝔸} {c c' : Tree S.R X}
    (hsup : Supports (↑D : Set 𝔸) c') (hle : 𝒮.Le Eq c c') {P : Set W} {Q : Set (X × W)}
    (ht : M.Triple c' P Q) : M.Triple c P Q := by
  intro h hP g w hj
  obtain ⟨hnf, hex⟩ := ht h hP g w hj
  refine ⟨fun hf => hnf (hle.proof_faults hE hsup hf), fun B x w' he => ?_⟩
  obtain ⟨B₁, x₁, w₁, x₁', e, rfl, he'⟩ := hle.proof_exits hE hsup he
  obtain ⟨B₂, x₂, h', w₂, e', r⟩ := hex B₁ x₁ w₁ he'
  exact ⟨B₂, x₂, h', w₂, e.trans e', r⟩

end Sched

end Machine

end SSA
