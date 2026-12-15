module

public import Silmaril.SSA.Krishnaswami.Par.Race.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Race.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {U Z : Type u} [Nominal 𝔸 U] [Nominal 𝔸 Z]

section SideStep

variable {X Y V : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 V] {f : X → Y → V}
  {k : Tree S.R X → Tree S.R Y → Tree S.R V} {D : Finset 𝔸} {c₁ : Tree S.R X}
  {c₂ : Tree S.R Y} {w w' : W} {B : Finset 𝔸}

theorem Step.proof_side_inv (h₁ : Supports (↑D : Set 𝔸) c₁) (h₂ : Supports (↑D : Set 𝔸) c₂)
    (hBD : Disjoint B D) {t : Tree S.R V} (h : M.Step (Tree.side f k c₁ c₂) w B t w') :
    (∃ c₁', M.Step c₁ w B c₁' w' ∧ t = k c₁' c₂) ∨
      ∃ x c₂', c₁ = Tree.ret x ∧ M.Step c₂ w B c₂' w' ∧ t = Tree.side f k (Tree.ret x) c₂' := by
  rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.side_bot] at h
    exact (not_step_bot M h).elim
  · rw [Tree.side_ret] at h
    rcases Tree.cases c₂ with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at h
      exact (not_step_bot M h).elim
    · rw [Tree.ret_bind] at h
      exact (not_step_ret M h).elim
    · obtain ⟨b, rfl, hst⟩ := Step.of_bind_node h₂ h hBD
      exact Or.inr ⟨x, κ b, rfl, hst, (Tree.side_ret f k x (κ b)).symm⟩
  · rw [Tree.side_node] at h
    obtain ⟨a', κ', O, b, he, hstep, hmem, hsub, -, hdis, rfl⟩ := h
    obtain rfl := Tree.node_act_inj he
    obtain rfl := Tree.node_inj he
    exact Or.inl ⟨κ b, ⟨a, κ, O, b, rfl, hstep, hmem, hsub, ⟨D, h₁, hBD⟩, hdis, rfl⟩, rfl⟩

end SideStep

namespace Sched

variable (𝒮 : M.Sched)

omit [Nominal 𝔸 Z] in
theorem proof_race_ret (t : Tree S.R U) (z : Z) :
    𝒮.race t (Tree.ret z) = Tree.ret (z, Tree.fs 𝔸 t) := by
  unfold race
  rw [Tree.dagger_fix]
  unfold raceBody
  rw [Tree.elimRet_ret, Tree.ret_bind]
  rfl

omit [Nominal 𝔸 Z] in
theorem proof_race_ret_left (u : U) (d : Tree S.R Z) :
    𝒮.race (Tree.ret u) d = d.bind fun z => Tree.ret (z, Tree.fs 𝔸 (Tree.ret u)) := by
  by_cases h : ∃ z, d = Tree.ret z
  · obtain ⟨z, rfl⟩ := h
    rw [proof_race_ret, Tree.ret_bind]
  · unfold race
    rw [Tree.dagger_fix]
    unfold raceBody
    rw [Tree.elimRet_of_ne fun z e => h ⟨z, e⟩, Tree.elimRet_ret, Tree.bind_assoc]
    congr 1
    funext z
    rw [Tree.ret_bind]
    rfl

omit [Nominal 𝔸 Z] in
open Classical in
theorem proof_race_eq {t : Tree S.R U} (ht : ∀ u, t ≠ Tree.ret u) {d : Tree S.R Z}
    (hd : ∀ z, d ≠ Tree.ret z) :
    𝒮.race t d = Tree.node 𝒮.ch fun b => if b = 𝒮.l then 𝒮.raceL t d else 𝒮.raceR t d := by
  unfold race
  rw [Tree.dagger_fix]
  unfold raceBody
  rw [Tree.elimRet_of_ne hd, Tree.elimRet_of_ne ht]
  unfold raceN
  rw [Tree.bind_node]
  congr 1
  funext b
  by_cases hb : b = 𝒮.l
  · rw [ite_eq_left hb, ite_eq_left hb]
    exact Tree.side_bind (fun (u : U) (z : Z) => (z, Tree.fs 𝔸 (Tree.ret u)))
      (fun (t : Tree S.R U) (d : Tree S.R Z) => (t, d)) (Tree.dagger 𝒮.raceBody) t d
  · rw [ite_eq_right hb, ite_eq_right hb]
    exact Tree.side_bind (fun (z : Z) (_ : U) => (z, Tree.fs 𝔸 t))
      (fun (d : Tree S.R Z) (t : Tree S.R U) => (t, d)) (Tree.dagger 𝒮.raceBody) d t

omit [Nominal 𝔸 Z] in
theorem proof_race_eq_raceL (u : U) (d : Tree S.R Z) :
    𝒮.race (Tree.ret u) d = 𝒮.raceL (Tree.ret u) d := by
  rw [proof_race_ret_left, raceL, Tree.side_ret]

omit [Nominal 𝔸 Z] in
theorem proof_raceL_ret_ret (u : U) (z : Z) :
    𝒮.raceL (Tree.ret u) (Tree.ret z) = 𝒮.race (Tree.ret u) (Tree.ret z) :=
  (𝒮.proof_race_eq_raceL u (Tree.ret z)).symm

open Classical in
theorem proof_smul_raceN (π : FinPerm 𝔸) (p : Tree S.R U × Tree S.R Z) :
    π • 𝒮.raceN p = 𝒮.raceN (π • p) := by
  unfold raceN
  rw [Tree.smul_node_fixed π (𝒮.fix_ch π)]
  congr 1
  funext b
  rw [𝒮.fix_res π⁻¹ b]
  by_cases hb : b = 𝒮.l
  · rw [ite_eq_left hb, ite_eq_left hb]
    refine Tree.smul_side' π (fun u z => ?_) (fun t u => by rw [Tree.smul_ret]; rfl) p.1 p.2
    show (Sum.inl (π • z, π • Tree.fs 𝔸 (Tree.ret u)) : _ ⊕ _) = _
    rw [Tree.smul_fs, Tree.smul_ret]
  · rw [ite_eq_right hb, ite_eq_right hb]
    refine Tree.smul_side' π (fun z u => ?_) (fun t u => by rw [Tree.smul_ret]; rfl) p.2 p.1
    show (Sum.inl (π • z, π • Tree.fs 𝔸 p.1) : _ ⊕ _) = _
    rw [Tree.smul_fs]
    rfl

theorem proof_smul_raceBody (π : FinPerm 𝔸) (p : Tree S.R U × Tree S.R Z) :
    π • 𝒮.raceBody p = 𝒮.raceBody (π • p) := by
  obtain ⟨t, d⟩ := p
  unfold raceBody
  show π • d.elimRet _ _ = (π • d).elimRet _ _
  by_cases hd : ∃ z, d = Tree.ret z
  · obtain ⟨z, rfl⟩ := hd
    rw [Tree.smul_ret, Tree.elimRet_ret, Tree.elimRet_ret, Tree.smul_ret]
    show Tree.ret (Sum.inl (π • z, π • Tree.fs 𝔸 t)) = _
    rw [Tree.smul_fs]
    rfl
  · have hd' : ∀ z, d ≠ Tree.ret z := fun z e => hd ⟨z, e⟩
    rw [Tree.elimRet_of_ne hd', Tree.elimRet_of_ne (Tree.smul_ne_ret π hd')]
    show π • t.elimRet _ _ = (π • t).elimRet _ _
    by_cases ht : ∃ u, t = Tree.ret u
    · obtain ⟨u, rfl⟩ := ht
      rw [Tree.smul_ret, Tree.elimRet_ret, Tree.elimRet_ret, Tree.smul_bind]
      congr 1
      funext z
      rw [Tree.smul_ret]
      show Tree.ret (Sum.inl (π • π⁻¹ • z, π • Tree.fs 𝔸 (Tree.ret u))) = _
      rw [smul_inv_smul, Tree.smul_fs, Tree.smul_ret]
    · have ht' : ∀ u, t ≠ Tree.ret u := fun u e => ht ⟨u, e⟩
      rw [Tree.elimRet_of_ne ht', Tree.elimRet_of_ne (Tree.smul_ne_ret π ht')]
      exact 𝒮.proof_smul_raceN π (t, d)

theorem proof_smul_race (π : FinPerm 𝔸) (t : Tree S.R U) (d : Tree S.R Z) :
    π • 𝒮.race t d = 𝒮.race (π • t) (π • d) :=
  FunSupports.dagger (s := (∅ : Set 𝔸)) (fun π _ p => 𝒮.proof_smul_raceBody π p) π
    (fun _ h => h.elim) (t, d)

theorem proof_smul_raceL (π : FinPerm 𝔸) (t : Tree S.R U) (d : Tree S.R Z) :
    π • 𝒮.raceL t d = 𝒮.raceL (π • t) (π • d) := by
  refine Tree.smul_side' π (fun u z => ?_) (fun t u => 𝒮.proof_smul_race π t u) t d
  show (π • z, π • Tree.fs 𝔸 (Tree.ret u)) = _
  rw [Tree.smul_fs, Tree.smul_ret]

theorem proof_smul_raceR (π : FinPerm 𝔸) (t : Tree S.R U) (d : Tree S.R Z) :
    π • 𝒮.raceR t d = 𝒮.raceR (π • t) (π • d) := by
  refine Tree.smul_side' π (fun z u => ?_) (fun d' t' => 𝒮.proof_smul_race π t' d') d t
  show (π • z, π • Tree.fs 𝔸 t) = _
  rw [Tree.smul_fs]

end Sched

namespace Known

variable {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W}

theorem proof_race (g : Known D t d w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.race t d) :=
  fun π hπ => by rw [𝒮.proof_smul_race, g.s₁ π hπ, g.s₂ π hπ]

theorem proof_raceL (g : Known D t d w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.raceL t d) :=
  fun π hπ => by rw [𝒮.proof_smul_raceL, g.s₁ π hπ, g.s₂ π hπ]

theorem proof_raceR (g : Known D t d w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.raceR t d) :=
  fun π hπ => by rw [𝒮.proof_smul_raceR, g.s₁ π hπ, g.s₂ π hπ]

end Known

theorem PDivUntil.proof_unfold {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W}
    (h : M.PDivUntil D t d w) : (∀ z, d ≠ Tree.ret z) ∧ (t = ⊥ ∨ d = ⊥ ∨
      ∃ B t' d' w', M.PStep t d w B t' d' w' ∧ Disjoint B D ∧ M.PDivUntil (D ∪ B) t' d' w') := by
  obtain ⟨I, hI, hstep⟩ := h
  obtain ⟨hd, h0 | h0 | ⟨B, t', d', w', hs, hdis, hI'⟩⟩ := hstep D t d w hI
  · exact ⟨hd, Or.inl h0⟩
  · exact ⟨hd, Or.inr (Or.inl h0)⟩
  · exact ⟨hd, Or.inr (Or.inr ⟨B, t', d', w', hs, hdis, I, hI', hstep⟩)⟩

namespace Sched

variable (𝒮 : M.Sched) {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W}

omit [Nominal 𝔸 Z] in
theorem proof_race_form_norm {T : Tree S.R (Z × FsTree 𝔸 S U)}
    (h : T = 𝒮.race t d ∨ (T = 𝒮.raceL t d ∧ ∀ z, d ≠ Tree.ret z) ∨
      (T = 𝒮.raceR t d ∧ ∀ z, d ≠ Tree.ret z)) :
    (∃ z, d = Tree.ret z ∧ T = Tree.ret (z, Tree.fs 𝔸 t)) ∨
      (T = 𝒮.race t d ∧ (∀ u, t ≠ Tree.ret u) ∧ ∀ z, d ≠ Tree.ret z) ∨
      (T = 𝒮.raceL t d ∧ ∀ z, d ≠ Tree.ret z) ∨ (T = 𝒮.raceR t d ∧ ∀ z, d ≠ Tree.ret z) := by
  rcases h with rfl | h | h
  · by_cases hd : ∃ z, d = Tree.ret z
    · obtain ⟨z, rfl⟩ := hd
      exact Or.inl ⟨z, rfl, 𝒮.proof_race_ret t z⟩
    · have hd' : ∀ z, d ≠ Tree.ret z := fun z e => hd ⟨z, e⟩
      by_cases ht : ∃ u, t = Tree.ret u
      · obtain ⟨u, rfl⟩ := ht
        exact Or.inr (Or.inr (Or.inl ⟨𝒮.proof_race_eq_raceL u d, hd'⟩))
      · exact Or.inr (Or.inl ⟨rfl, fun u e => ht ⟨u, e⟩, hd'⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem proof_race_step_ret_left {u : U} (g : Known D (Tree.ret u : Tree S.R U) d w) {B : Finset 𝔸}
    {d' : Tree S.R Z} {w' : W} (hs : M.Step d w B d' w') (hd : Disjoint B D) :
    M.Step (𝒮.race (Tree.ret u) d) w B (𝒮.race (Tree.ret u) d') w' := by
  rw [proof_race_ret_left, proof_race_ret_left]
  refine hs.bind (sd := D) (fun π hπ z => ?_) hd
  have := Tree.ret_inj ((Tree.smul_ret π u).symm.trans (g.s₁ π hπ))
  rw [Tree.smul_ret]
  show Tree.ret (π • z, π • Tree.fs 𝔸 (Tree.ret u)) = _
  rw [Tree.smul_fs, Tree.smul_ret, this]

theorem proof_race_step_left (ht : ∀ u, t ≠ Tree.ret u) (hd : ∀ z, d ≠ Tree.ret z)
    (hs : Supports (↑D : Set 𝔸) (𝒮.race t d))
    (w : W) : M.Step (𝒮.race t d) w ∅ (𝒮.raceL t d) w :=
  ⟨𝒮.ch, _, _, 𝒮.l, 𝒮.proof_race_eq ht hd, 𝒮.step_eq w, Or.inl rfl, Finset.empty_subset _,
    ⟨D, hs, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, (ite_eq_left rfl).symm⟩

theorem proof_race_step_right (ht : ∀ u, t ≠ Tree.ret u) (hd : ∀ z, d ≠ Tree.ret z)
    (hs : Supports (↑D : Set 𝔸) (𝒮.race t d))
    (w : W) : M.Step (𝒮.race t d) w ∅ (𝒮.raceR t d) w :=
  ⟨𝒮.ch, _, _, 𝒮.r, 𝒮.proof_race_eq ht hd, 𝒮.step_eq w, Or.inr rfl, Finset.empty_subset _,
    ⟨D, hs, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _,
    (ite_eq_right 𝒮.ne.symm).symm⟩

theorem proof_race_step_inv (ht : ∀ u, t ≠ Tree.ret u) (hd : ∀ z, d ≠ Tree.ret z) {B : Finset 𝔸}
    {T : Tree S.R (Z × FsTree 𝔸 S U)} {w' : W} (h : M.Step (𝒮.race t d) w B T w') :
    B = ∅ ∧ w' = w ∧ (T = 𝒮.raceL t d ∨ T = 𝒮.raceR t d) := by
  obtain ⟨a, κ, O, b, he, hstep, hmem, hsub, -, -, rfl⟩ := h
  rw [𝒮.proof_race_eq ht hd] at he
  obtain rfl := Tree.node_act_inj he
  obtain rfl := Tree.node_inj he
  rw [𝒮.step_eq] at hstep
  obtain rfl := Option.some.inj hstep
  rcases hmem with h | h
  · obtain ⟨e, rfl⟩ := res_eq_empty h hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, Or.inl (ite_eq_left rfl)⟩
  · obtain ⟨e, rfl⟩ := res_eq_empty h hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, Or.inr (ite_eq_right 𝒮.ne.symm)⟩

theorem proof_pUntil_of_exitsD (hI : M.NoInvent) {D : Finset 𝔸} {T : Tree S.R (Z × FsTree 𝔸 S U)}
    {w w' : W} {B : Finset 𝔸} {p : Z × FsTree 𝔸 S U} (h : M.ExitsD D T w B p w') :
    ∀ (t : Tree S.R U) (d : Tree S.R Z), Known D t d w →
      (T = 𝒮.race t d ∨ (T = 𝒮.raceL t d ∧ ∀ z, d ≠ Tree.ret z) ∨
        (T = 𝒮.raceR t d ∧ ∀ z, d ≠ Tree.ret z)) →
      ∃ t', p.2 = Tree.fs 𝔸 t' ∧ M.PUntil D t d w B t' p.1 w' := by
  induction h with
  | ret D p w =>
    intro t d _ ht
    rcases 𝒮.proof_race_form_norm ht with ⟨z, rfl, e⟩ | ⟨e, ht', hd⟩ | ⟨e, hd⟩ | ⟨e, hd⟩
    · obtain rfl := Tree.ret_inj e
      exact ⟨t, rfl, PUntil.done D t z w⟩
    · rw [𝒮.proof_race_eq ht' hd] at e
      exact (Tree.ret_ne_node _ _ _ e).elim
    · obtain ⟨u, z, -, rfl, -⟩ := Tree.side_eq_ret e.symm
      exact (hd z rfl).elim
    · obtain ⟨z, u, rfl, -, -⟩ := Tree.side_eq_ret e.symm
      exact (hd z rfl).elim
  | @step D T T' w w' w'' B B' p hs hdis _ ih =>
    intro t d g ht
    rcases 𝒮.proof_race_form_norm ht with ⟨z, rfl, rfl⟩ | ⟨rfl, ht', hd'⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · exact (not_step_ret M hs).elim
    · obtain ⟨rfl, rfl, ht⟩ := 𝒮.proof_race_step_inv ht' hd' hs
      rw [Finset.union_empty] at ih
      rw [Finset.empty_union]
      rcases ht with e | e
      · exact ih t d g (Or.inr (Or.inl ⟨e, hd'⟩))
      · exact ih t d g (Or.inr (Or.inr ⟨e, hd'⟩))
    · rcases Step.proof_side_inv g.s₁ g.s₂ hdis hs with ⟨t₁, hst, rfl⟩ | ⟨u, d₁, rfl, hst, rfl⟩
      · obtain ⟨t', e, hu⟩ := ih t₁ d (g.left hI hst) (Or.inl rfl)
        exact ⟨t', e, PUntil.left hst hd hdis hu⟩
      · by_cases hd₁ : ∃ z, d₁ = Tree.ret z
        · obtain ⟨z, rfl⟩ := hd₁
          obtain ⟨t', e, hu⟩ := ih _ _ (g.right hI hst) (Or.inl (𝒮.proof_raceL_ret_ret u z))
          exact ⟨t', e, PUntil.right hst hdis hu⟩
        · obtain ⟨t', e, hu⟩ := ih _ d₁ (g.right hI hst)
            (Or.inr (Or.inl ⟨rfl, fun z hz => hd₁ ⟨z, hz⟩⟩))
          exact ⟨t', e, PUntil.right hst hdis hu⟩
    · rcases Step.proof_side_inv g.s₂ g.s₁ hdis hs with ⟨d₁, hst, rfl⟩ | ⟨z, t₁, rfl, -, -⟩
      · obtain ⟨t', e, hu⟩ := ih t d₁ (g.right hI hst) (Or.inl rfl)
        exact ⟨t', e, PUntil.right hst hdis hu⟩
      · exact (hd z rfl).elim

theorem proof_exitsD_of_pUntil (hI : M.NoInvent) {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z}
    {w w' : W} {B : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B t' z w') :
    Known D t d w → M.ExitsD D (𝒮.race t d) w B (z, Tree.fs 𝔸 t') w' := by
  induction h with
  | done D t z w =>
    intro _
    rw [proof_race_ret]
    exact ExitsD.ret _ _ _
  | @left D t t₁ t' d w w₁ w' B B' z hs hd hdis _ ih =>
    intro g
    have ht : ∀ u, t ≠ Tree.ret u := fun u e => M.not_step_ret (e ▸ hs)
    have h2 := ExitsD.step (Step.side hs (g.proof_raceL 𝒮) hdis) hdis (ih (g.left hI hs))
    have h1 := ExitsD.step (𝒮.proof_race_step_left ht hd (g.proof_race 𝒮) _) (Finset.disjoint_empty_left _)
      (by rw [Finset.union_empty]; exact h2)
    rwa [Finset.empty_union] at h1
  | @right D t t' d d₁ w w₁ w' B B' z hs hdis _ ih =>
    intro g
    have hd : ∀ z, d ≠ Tree.ret z := fun z e => M.not_step_ret (e ▸ hs)
    by_cases ht : ∃ u, t = Tree.ret u
    · obtain ⟨u, rfl⟩ := ht
      exact ExitsD.step (𝒮.proof_race_step_ret_left g hs hdis) hdis (ih (g.right hI hs))
    · have h2 := ExitsD.step (Step.side hs (g.proof_raceR 𝒮) hdis) hdis (ih (g.right hI hs))
      have h1 := ExitsD.step (𝒮.proof_race_step_right (fun u e => ht ⟨u, e⟩) hd (g.proof_race 𝒮) _)
        (Finset.disjoint_empty_left _) (by rw [Finset.union_empty]; exact h2)
      rwa [Finset.empty_union] at h1

theorem proof_exitsD_race_iff (hI : M.NoInvent) (g : Known D t d w) {B : Finset 𝔸} {z : Z}
    {r : FsTree 𝔸 S U} {w' : W} :
    M.ExitsD D (𝒮.race t d) w B (z, r) w' ↔
      ∃ t', r = Tree.fs 𝔸 t' ∧ M.PUntil D t d w B t' z w' :=
  ⟨fun h => 𝒮.proof_pUntil_of_exitsD hI h t d g (Or.inl rfl),
    fun ⟨_, e, h⟩ => e ▸ 𝒮.proof_exitsD_of_pUntil hI h g⟩

theorem proof_divD_of_pDivUntil (hI : M.NoInvent) (h : M.PDivUntil D t d w) (g : Known D t d w) :
    M.DivD D (𝒮.race t d) w := by
  let I₀ : Finset 𝔸 → Tree S.R (Z × FsTree 𝔸 S U) → W → Prop := fun D T w =>
    ∃ (t : Tree S.R U) (d : Tree S.R Z), Known D t d w ∧ M.PDivUntil D t d w ∧ T = 𝒮.race t d
  refine ⟨fun D T w => T = ⊥ ∨ I₀ D T w ∨
    ∃ B T' w', M.Step T w B T' w' ∧ Disjoint B D ∧ I₀ (D ∪ B) T' w',
    Or.inr (Or.inl ⟨t, d, g, h, rfl⟩), ?_⟩
  rintro D T w (rfl | ⟨t, d, g, hd, rfl⟩ | ⟨B, T', w', hs, hdis, hI₀⟩)
  · exact Or.inl rfl
  · obtain ⟨hnr, hcase⟩ := hd.proof_unfold
    rcases hcase with rfl | rfl | ⟨B, t', d', w', hp, hdis, hd'⟩
    · exact Or.inr ⟨∅, _, w, 𝒮.proof_race_step_left (fun u e => Tree.bot_ne_ret u e) hnr (g.proof_race 𝒮) w,
        Finset.disjoint_empty_left D, Or.inl (Tree.side_bot _ _ _)⟩
    · by_cases ht : ∃ u, t = Tree.ret u
      · obtain ⟨u, rfl⟩ := ht
        left
        rw [proof_race_ret_left, Tree.bot_bind]
      · exact Or.inr ⟨∅, _, w, 𝒮.proof_race_step_right (fun u e => ht ⟨u, e⟩) hnr (g.proof_race 𝒮) w,
          Finset.disjoint_empty_left D, Or.inl (Tree.side_bot _ _ _)⟩
    · right
      cases hp with
      | left hs =>
        have ht : ∀ u, t ≠ Tree.ret u := fun u e => M.not_step_ret (e ▸ hs)
        refine ⟨∅, _, w, 𝒮.proof_race_step_left ht hnr (g.proof_race 𝒮) w, Finset.disjoint_empty_left D, ?_⟩
        rw [Finset.union_empty]
        exact Or.inr (Or.inr ⟨B, _, w', Step.side hs (g.proof_raceL 𝒮) hdis, hdis,
          t', d, g.left hI hs, hd', rfl⟩)
      | right hs =>
        by_cases ht : ∃ u, t = Tree.ret u
        · obtain ⟨u, rfl⟩ := ht
          exact ⟨B, _, w', 𝒮.proof_race_step_ret_left g hs hdis, hdis,
            Or.inr (Or.inl ⟨_, d', g.right hI hs, hd', rfl⟩)⟩
        · refine ⟨∅, _, w, 𝒮.proof_race_step_right (fun u e => ht ⟨u, e⟩) hnr (g.proof_race 𝒮) w,
            Finset.disjoint_empty_left D, ?_⟩
          rw [Finset.union_empty]
          exact Or.inr (Or.inr ⟨B, _, w', Step.side hs (g.proof_raceR 𝒮) hdis, hdis,
            t, d', g.right hI hs, hd', rfl⟩)
  · exact Or.inr ⟨B, T', w', hs, hdis, Or.inr (Or.inl hI₀)⟩

theorem proof_pDivUntil_of_divD (hI : M.NoInvent) (h : M.DivD D (𝒮.race t d) w) (g : Known D t d w) :
    M.PDivUntil D t d w := by
  refine ⟨fun D t d w => Known D t d w ∧ (M.DivD D (𝒮.race t d) w ∨
    ((∀ z, d ≠ Tree.ret z) ∧ M.DivD D (𝒮.raceL t d) w) ∨
    ((∀ z, d ≠ Tree.ret z) ∧ M.DivD D (𝒮.raceR t d) w)), ⟨g, Or.inl h⟩, ?_⟩
  have hL : ∀ (D : Finset 𝔸) (t : Tree S.R U) (d : Tree S.R Z) (w : W), Known D t d w →
      (∀ z, d ≠ Tree.ret z) → M.DivD D (𝒮.raceL t d) w → t = ⊥ ∨ d = ⊥ ∨
      ∃ B t' d' w', M.PStep t d w B t' d' w' ∧ Disjoint B D ∧ (Known (D ∪ B) t' d' w' ∧
        (M.DivD (D ∪ B) (𝒮.race t' d') w' ∨
          ((∀ z, d' ≠ Tree.ret z) ∧ M.DivD (D ∪ B) (𝒮.raceL t' d') w') ∨
          ((∀ z, d' ≠ Tree.ret z) ∧ M.DivD (D ∪ B) (𝒮.raceR t' d') w'))) := by
    intro D t d w g _ h
    rcases h.unfold with e | ⟨B, T, w', hs, hdis, hd⟩
    · rcases Tree.side_eq_bot e with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rcases Step.proof_side_inv g.s₁ g.s₂ hdis hs with ⟨t₁, hst, rfl⟩ | ⟨u, d₁, rfl, hst, rfl⟩
      · exact Or.inr (Or.inr ⟨B, t₁, d, w', PStep.left hst, hdis, g.left hI hst, Or.inl hd⟩)
      · refine Or.inr (Or.inr ⟨B, _, d₁, w', PStep.right hst, hdis, g.right hI hst, ?_⟩)
        by_cases hd₁ : ∃ z, d₁ = Tree.ret z
        · obtain ⟨z, rfl⟩ := hd₁
          exact Or.inl (by rw [← 𝒮.proof_raceL_ret_ret u z]; exact hd)
        · exact Or.inr (Or.inl ⟨fun z hz => hd₁ ⟨z, hz⟩, hd⟩)
  have hR : ∀ (D : Finset 𝔸) (t : Tree S.R U) (d : Tree S.R Z) (w : W), Known D t d w →
      (∀ z, d ≠ Tree.ret z) → M.DivD D (𝒮.raceR t d) w → t = ⊥ ∨ d = ⊥ ∨
      ∃ B t' d' w', M.PStep t d w B t' d' w' ∧ Disjoint B D ∧ (Known (D ∪ B) t' d' w' ∧
        (M.DivD (D ∪ B) (𝒮.race t' d') w' ∨
          ((∀ z, d' ≠ Tree.ret z) ∧ M.DivD (D ∪ B) (𝒮.raceL t' d') w') ∨
          ((∀ z, d' ≠ Tree.ret z) ∧ M.DivD (D ∪ B) (𝒮.raceR t' d') w'))) := by
    intro D t d w g hnr h
    rcases h.unfold with e | ⟨B, T, w', hs, hdis, hd⟩
    · rcases Tree.side_eq_bot e with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inl e
    · rcases Step.proof_side_inv g.s₂ g.s₁ hdis hs with ⟨d₁, hst, rfl⟩ | ⟨z, t₁, rfl, -, -⟩
      · exact Or.inr (Or.inr ⟨B, t, d₁, w', PStep.right hst, hdis, g.right hI hst, Or.inl hd⟩)
      · exact (hnr z rfl).elim
  rintro D t d w ⟨g, h | ⟨hnr, h⟩ | ⟨hnr, h⟩⟩
  · have hnr : ∀ z, d ≠ Tree.ret z := by
      rintro z rfl
      rw [proof_race_ret] at h
      rcases h.unfold with e | ⟨B, T, w', hs, -, -⟩
      · exact Tree.bot_ne_ret _ e.symm
      · exact not_step_ret M hs
    refine ⟨hnr, ?_⟩
    by_cases ht : ∃ u, t = Tree.ret u
    · obtain ⟨u, rfl⟩ := ht
      rw [proof_race_eq_raceL] at h
      exact hL D _ d w g hnr h
    · have ht' : ∀ u, t ≠ Tree.ret u := fun u e => ht ⟨u, e⟩
      rcases h.unfold with e | ⟨B, T, w', hs, hdis, hd⟩
      · rw [𝒮.proof_race_eq ht' hnr] at e
        exact (Tree.bot_ne_node _ _ e.symm).elim
      · obtain ⟨rfl, rfl, ht⟩ := 𝒮.proof_race_step_inv ht' hnr hs
        rw [Finset.union_empty] at hd
        rcases ht with rfl | rfl
        · exact hL D t d w' g hnr hd
        · exact hR D t d w' g hnr hd
  · exact ⟨hnr, hL D t d w g hnr h⟩
  · exact ⟨hnr, hR D t d w g hnr h⟩

theorem proof_divD_race_iff (hI : M.NoInvent) (g : Known D t d w) :
    M.DivD D (𝒮.race t d) w ↔ M.PDivUntil D t d w :=
  ⟨fun h => 𝒮.proof_pDivUntil_of_divD hI h g, fun h => 𝒮.proof_divD_of_pDivUntil hI h g⟩

theorem proof_pReaches_of_reachesAv_race (hI : M.NoInvent) {D : Finset 𝔸}
    {T T' : Tree S.R (Z × FsTree 𝔸 S U)} {w w' : W} (h : M.ReachesAv D T w T' w') :
    ∀ (t : Tree S.R U) (d : Tree S.R Z), Known D t d w →
      (T = 𝒮.race t d ∨ (T = 𝒮.raceL t d ∧ ∀ z, d ≠ Tree.ret z) ∨
        (T = 𝒮.raceR t d ∧ ∀ z, d ≠ Tree.ret z)) →
      ∃ e₁ e₂, M.PReaches D t d w e₁ e₂ w' ∧
        (T' = 𝒮.race e₁ e₂ ∨ (T' = 𝒮.raceL e₁ e₂ ∧ ∀ z, e₂ ≠ Tree.ret z) ∨
          (T' = 𝒮.raceR e₁ e₂ ∧ ∀ z, e₂ ≠ Tree.ret z)) := by
  induction h with
  | refl D T w => exact fun t d _ ht => ⟨t, d, PReaches.refl D t d w, ht⟩
  | @step D T T₁ T' w w₁ w' B N hs hd _ ih =>
    intro t d g ht
    have hts : Supports (↑D : Set 𝔸) T := by
      rcases ht with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [g.proof_race 𝒮, g.proof_raceL 𝒮, g.proof_raceR 𝒮]
    have e : D ∪ supp w ∪ N = D ∪ B := by
      have hN := hs.names_subset hI hts
      rw [Finset.union_eq_left.2 g.sw] at hN ⊢
      exact Finset.Subset.antisymm (Finset.union_subset Finset.subset_union_left hN)
        (Finset.union_subset_union_right hs.subset)
    rw [e] at ih
    replace hs := hs.step
    rcases 𝒮.proof_race_form_norm ht with ⟨z, rfl, rfl⟩ | ⟨rfl, ht', hnr⟩ | ⟨rfl, hnr⟩ | ⟨rfl, hnr⟩
    · exact (not_step_ret M hs).elim
    · obtain ⟨rfl, rfl, ht⟩ := 𝒮.proof_race_step_inv ht' hnr hs
      rw [Finset.union_empty] at ih
      rcases ht with e | e
      · exact ih t d g (Or.inr (Or.inl ⟨e, hnr⟩))
      · exact ih t d g (Or.inr (Or.inr ⟨e, hnr⟩))
    · rcases Step.proof_side_inv g.s₁ g.s₂ hd hs with ⟨t₁, hst, rfl⟩ | ⟨u, d₁, rfl, hst, rfl⟩
      · obtain ⟨e₁, e₂, hr, hf⟩ := ih t₁ d (g.left hI hst) (Or.inl rfl)
        exact ⟨e₁, e₂, PReaches.step (PStep.left hst) hd hr, hf⟩
      · by_cases hd₁ : ∃ z, d₁ = Tree.ret z
        · obtain ⟨z, rfl⟩ := hd₁
          obtain ⟨e₁, e₂, hr, hf⟩ := ih _ _ (g.right hI hst) (Or.inl (𝒮.proof_raceL_ret_ret u z))
          exact ⟨e₁, e₂, PReaches.step (PStep.right hst) hd hr, hf⟩
        · obtain ⟨e₁, e₂, hr, hf⟩ := ih _ d₁ (g.right hI hst)
            (Or.inr (Or.inl ⟨rfl, fun z hz => hd₁ ⟨z, hz⟩⟩))
          exact ⟨e₁, e₂, PReaches.step (PStep.right hst) hd hr, hf⟩
    · rcases Step.proof_side_inv g.s₂ g.s₁ hd hs with ⟨d₁, hst, rfl⟩ | ⟨z, t₁, rfl, -, -⟩
      · obtain ⟨e₁, e₂, hr, hf⟩ := ih t d₁ (g.right hI hst) (Or.inl rfl)
        exact ⟨e₁, e₂, PReaches.step (PStep.right hst) hd hr, hf⟩
      · exact (hnr z rfl).elim

theorem proof_not_faults_race (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D t d w)
    (hsafe : ∀ e₁ e₂ w', M.PReaches D t d w e₁ e₂ w' → (∀ z, e₂ ≠ Tree.ret z) →
      (∀ a κ, e₁ = Tree.node a κ → M.step a w' ≠ none) ∧
      (∀ a κ, e₂ = Tree.node a κ → M.step a w' ≠ none)) :
    ¬ M.Faults (𝒮.race t d) w := by
  intro hf
  obtain ⟨T', w', a, κ, hr, rfl, hnone⟩ :=
    Halts.avoiding hE (P := fun a w => M.step a w = none) (fun π a w h => hE.fault π a w h)
      ((faults_iff_halts M _ _).1 hf) D
  obtain ⟨e₁, e₂, hp, hform⟩ := 𝒮.proof_pReaches_of_reachesAv_race hI hr t d g (Or.inl rfl)
  rcases 𝒮.proof_race_form_norm hform with ⟨z, rfl, e⟩ | ⟨e, ht', hd'⟩ | ⟨e, hnr⟩ | ⟨e, hnr⟩
  · exact Tree.ret_ne_node _ _ _ e.symm
  · rw [𝒮.proof_race_eq ht' hd'] at e
    obtain rfl := Tree.node_act_inj e
    rw [𝒮.step_eq] at hnone
    cases hnone
  · rcases Tree.side_eq_node e.symm with ⟨κ', rfl⟩ | ⟨x, κ', rfl, rfl⟩
    · exact (hsafe _ _ _ hp hnr).1 a κ' rfl hnone
    · exact (hsafe _ _ _ hp hnr).2 a κ' rfl hnone
  · rcases Tree.side_eq_node e.symm with ⟨κ', rfl⟩ | ⟨z, κ', rfl, rfl⟩
    · exact (hsafe _ _ _ hp hnr).2 a κ' rfl hnone
    · exact (hnr z rfl).elim

end Sched

theorem PExits.proof_of_ret_right {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w w' : W}
    {B : Finset 𝔸} {u : U} {y : Z} (h : M.PExits D t d w B u y w') :
    ∀ z, d = Tree.ret z → y = z ∧ M.ExitsD D t w B u w' := by
  induction h with
  | ret D x y w => exact fun z e => ⟨Tree.ret_inj e, ExitsD.ret D x w⟩
  | step hp hd _ ih =>
    rintro z rfl
    cases hp with
    | left hs => exact ⟨(ih z rfl).1, ExitsD.step hs hd (ih z rfl).2⟩
    | right hs => exact (not_step_ret M hs).elim

theorem PExits.proof_until {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w w' : W}
    {B : Finset 𝔸} {u : U} {z : Z} (h : M.PExits D t d w B u z w') :
    ∃ B₁ B₂ t' w₁, M.PUntil D t d w B₁ t' z w₁ ∧ M.ExitsD (D ∪ B₁) t' w₁ B₂ u w' ∧
      B = B₁ ∪ B₂ := by
  induction h with
  | ret D x y w =>
    exact ⟨∅, ∅, _, w, PUntil.done D _ y w, ExitsD.ret _ x w, (Finset.union_empty _).symm⟩
  | @step D c₁ c₁' c₂ c₂' w w' w'' B B' x y hp hd hrest ih =>
    obtain ⟨B₁, B₂, t', w₁, hu, he, rfl⟩ := ih
    cases hp with
    | left hs =>
      by_cases hd' : ∃ z, c₂ = Tree.ret z
      · obtain ⟨z, rfl⟩ := hd'
        obtain ⟨rfl, hex⟩ := (PExits.step (PStep.left hs) hd hrest).proof_of_ret_right z rfl
        exact ⟨∅, _, c₁, w, PUntil.done D c₁ _ w, by rwa [Finset.union_empty],
          (Finset.empty_union _).symm⟩
      · exact ⟨B ∪ B₁, B₂, t', w₁, PUntil.left hs (fun z hz => hd' ⟨z, hz⟩) hd hu,
          by rwa [← Finset.union_assoc], (Finset.union_assoc _ _ _).symm⟩
    | right hs =>
      exact ⟨B ∪ B₁, B₂, t', w₁, PUntil.right hs hd hu, by rwa [← Finset.union_assoc],
        (Finset.union_assoc _ _ _).symm⟩

theorem PUntil.proof_pExits {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z} {w w₁ : W}
    {B₁ : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B₁ t' z w₁) :
    ∀ {B₂ : Finset 𝔸} {u : U} {w' : W}, M.ExitsD (D ∪ B₁) t' w₁ B₂ u w' →
      M.PExits D t d w (B₁ ∪ B₂) u z w' := by
  induction h with
  | done D t z w =>
    intro B₂ u w' he
    rw [Finset.union_empty] at he
    rw [Finset.empty_union]
    exact he.pExits_left z
  | left hs _ hdis _ ih =>
    intro B₂ u w' he
    rw [Finset.union_assoc]
    exact PExits.step (PStep.left hs) hdis (ih (by rwa [Finset.union_assoc]))
  | right hs hdis _ ih =>
    intro B₂ u w' he
    rw [Finset.union_assoc]
    exact PExits.step (PStep.right hs) hdis (ih (by rwa [Finset.union_assoc]))

theorem PUntil.proof_supports (hI : M.NoInvent) {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z}
    {w w₁ : W} {B₁ : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B₁ t' z w₁) :
    Known D t d w → Supports (↑(D ∪ B₁) : Set 𝔸) t' := by
  induction h with
  | done D t z w =>
    intro g
    rw [Finset.union_empty]
    exact g.s₁
  | left hs _ _ _ ih =>
    intro g
    rw [← Finset.union_assoc]
    exact ih (g.left hI hs)
  | right hs _ _ ih =>
    intro g
    rw [← Finset.union_assoc]
    exact ih (g.right hI hs)

theorem proof_pExits_iff_until {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w w' : W}
    {B : Finset 𝔸} {u : U} {z : Z} :
    M.PExits D t d w B u z w' ↔
      ∃ B₁ B₂ t' w₁, M.PUntil D t d w B₁ t' z w₁ ∧ M.ExitsD (D ∪ B₁) t' w₁ B₂ u w' ∧
        B = B₁ ∪ B₂ :=
  ⟨PExits.proof_until, fun ⟨_, _, _, _, hu, he, e⟩ => e ▸ hu.proof_pExits he⟩

theorem Sched.proof_race_then_iff (𝒮 : M.Sched) (hI : M.NoInvent) {D : Finset 𝔸} {t : Tree S.R U}
    {d : Tree S.R Z} {w w' : W} (g : Known D t d w) {B : Finset 𝔸} {u : U} {z : Z} :
    (∃ B₁ B₂ r w₁, M.ExitsD D (𝒮.race t d) w B₁ (z, r) w₁ ∧
        M.ExitsD (D ∪ B₁) r.1 w₁ B₂ u w' ∧ B = B₁ ∪ B₂) ↔
      M.PExits D t d w B u z w' := by
  rw [proof_pExits_iff_until]
  constructor
  · rintro ⟨B₁, B₂, r, w₁, h1, h2, rfl⟩
    obtain ⟨t', rfl, hu⟩ := (𝒮.proof_exitsD_race_iff hI g).1 h1
    rw [Tree.fs_val (hu.proof_supports hI g)] at h2
    exact ⟨B₁, B₂, t', w₁, hu, h2, rfl⟩
  · rintro ⟨B₁, B₂, t', w₁, hu, he, rfl⟩
    refine ⟨B₁, B₂, Tree.fs 𝔸 t', w₁, (𝒮.proof_exitsD_race_iff hI g).2 ⟨t', rfl, hu⟩, ?_, rfl⟩
    rw [Tree.fs_val (hu.proof_supports hI g)]
    exact he

theorem PDiv.proof_of_ret_right {D : Finset 𝔸} {t : Tree S.R U} {z : Z} {w : W}
    (h : M.PDiv D t (Tree.ret z : Tree S.R Z) w) : M.DivD D t w := by
  refine ⟨fun D t w => M.PDiv D t (Tree.ret z : Tree S.R Z) w, h, ?_⟩
  intro D t w h
  rcases h.unfold with h0 | h0 | ⟨B, t', d', w', hp, hdis, hd⟩
  · exact Or.inl h0
  · exact (Tree.bot_ne_ret z h0.symm).elim
  · cases hp with
    | left hs => exact Or.inr ⟨B, t', w', hs, hdis, hd⟩
    | right hs => exact (not_step_ret M hs).elim

theorem PDivUntil.proof_pDiv {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W}
    (h : M.PDivUntil D t d w) : M.PDiv D t d w := by
  refine ⟨fun D t d w => M.PDivUntil D t d w, h, ?_⟩
  intro D t d w h
  rcases h.proof_unfold.2 with h0 | h0 | ⟨B, t', d', w', hp, hdis, hd⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr ⟨B, t', d', w', hp, hdis, hd⟩)

theorem PUntil.proof_pDiv {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z} {w w₁ : W}
    {B₁ : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B₁ t' z w₁) :
    M.DivD (D ∪ B₁) t' w₁ → M.PDiv D t d w := by
  induction h with
  | done D t z w =>
    intro hd
    rw [Finset.union_empty] at hd
    exact hd.pDiv_left _
  | left hs _ hdis _ ih =>
    intro hd
    exact PDiv.step (PStep.left hs) hdis (ih (by rwa [Finset.union_assoc]))
  | right hs hdis _ ih =>
    intro hd
    exact PDiv.step (PStep.right hs) hdis (ih (by rwa [Finset.union_assoc]))

theorem PDiv.proof_until {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W}
    (h : M.PDiv D t d w) : M.PDivUntil D t d w ∨
      ∃ B₁ t' z w₁, M.PUntil D t d w B₁ t' z w₁ ∧ M.DivD (D ∪ B₁) t' w₁ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnd, hne⟩ := hcon
  apply hnd
  refine ⟨fun D t d w => M.PDiv D t d w ∧
    ¬ ∃ B₁ t' z w₁, M.PUntil D t d w B₁ t' z w₁ ∧ M.DivD (D ∪ B₁) t' w₁, ⟨h, hne⟩, ?_⟩
  rintro D t d w ⟨hdiv, hne⟩
  have hd : ∀ z, d ≠ Tree.ret z := by
    rintro z rfl
    exact hne ⟨∅, t, z, w, PUntil.done D t z w, by
      rw [Finset.union_empty]; exact hdiv.proof_of_ret_right⟩
  refine ⟨hd, ?_⟩
  rcases hdiv.unfold with h0 | h0 | ⟨B, t', d', w', hp, hdis, hdiv'⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)
  · refine Or.inr (Or.inr ⟨B, t', d', w', hp, hdis, hdiv', ?_⟩)
    rintro ⟨B₁, t'', z, w₁, hu, hdv⟩
    apply hne
    cases hp with
    | left hs =>
      exact ⟨B ∪ B₁, t'', z, w₁, PUntil.left hs hd hdis hu, by rwa [← Finset.union_assoc]⟩
    | right hs =>
      exact ⟨B ∪ B₁, t'', z, w₁, PUntil.right hs hdis hu, by rwa [← Finset.union_assoc]⟩

theorem proof_pDiv_iff_until {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W} :
    M.PDiv D t d w ↔ M.PDivUntil D t d w ∨
      ∃ B₁ t' z w₁, M.PUntil D t d w B₁ t' z w₁ ∧ M.DivD (D ∪ B₁) t' w₁ :=
  ⟨PDiv.proof_until, fun h => h.elim PDivUntil.proof_pDiv fun ⟨_, _, _, _, hu, hd⟩ => hu.proof_pDiv hd⟩

theorem Sched.proof_race_then_div_iff (𝒮 : M.Sched) (hI : M.NoInvent) {D : Finset 𝔸}
    {t : Tree S.R U} {d : Tree S.R Z} {w : W} (g : Known D t d w) :
    (M.DivD D (𝒮.race t d) w ∨ ∃ B₁ z r w₁, M.ExitsD D (𝒮.race t d) w B₁ (z, r) w₁ ∧
        M.DivD (D ∪ B₁) r.1 w₁) ↔ M.PDiv D t d w := by
  rw [proof_pDiv_iff_until, 𝒮.proof_divD_race_iff hI g]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨B₁, z, r, w₁, h1, h2⟩
    obtain ⟨t', rfl, hu⟩ := (𝒮.proof_exitsD_race_iff hI g).1 h1
    rw [Tree.fs_val (hu.proof_supports hI g)] at h2
    exact ⟨B₁, t', z, w₁, hu, h2⟩
  · rintro ⟨B₁, t', z, w₁, hu, hd⟩
    refine ⟨B₁, z, Tree.fs 𝔸 t', w₁, (𝒮.proof_exitsD_race_iff hI g).2 ⟨t', rfl, hu⟩, ?_⟩
    rw [Tree.fs_val (hu.proof_supports hI g)]
    exact hd

theorem PUntil.proof_pReaches {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z} {w w₁ : W}
    {B₁ : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B₁ t' z w₁) :
    ∀ {e₁ : Tree S.R U} {e₂ : Tree S.R Z} {w' : W},
      M.PReaches (D ∪ B₁) t' (Tree.ret z) w₁ e₁ e₂ w' → M.PReaches D t d w e₁ e₂ w' := by
  induction h with
  | done D t z w =>
    intro e₁ e₂ w' hr
    rwa [Finset.union_empty] at hr
  | left hs _ hdis _ ih =>
    intro e₁ e₂ w' hr
    exact PReaches.step (PStep.left hs) hdis (ih (by rwa [Finset.union_assoc]))
  | right hs hdis _ ih =>
    intro e₁ e₂ w' hr
    exact PReaches.step (PStep.right hs) hdis (ih (by rwa [Finset.union_assoc]))

theorem PReaches.proof_ret_right {V : Type u} [Nominal 𝔸 V] {D : Finset 𝔸} {t e₁ : Tree S.R U}
    {e₂ : Tree S.R Z} {d : Tree S.R Z} {w w' : W} (h : M.PReaches D t d w e₁ e₂ w') :
    ∀ z, d = Tree.ret z → ∀ v : V, e₂ = Tree.ret z ∧
      M.PReaches D t (Tree.ret v : Tree S.R V) w e₁ (Tree.ret v) w' := by
  induction h with
  | refl D c₁ c₂ w => exact fun z e v => ⟨e, PReaches.refl D c₁ _ w⟩
  | step hp hdis _ ih =>
    rintro z rfl v
    cases hp with
    | left hs => exact ⟨(ih z rfl v).1, PReaches.step (PStep.left hs) hdis (ih z rfl v).2⟩
    | right hs => exact (not_step_ret M hs).elim

end Machine

end SSA
