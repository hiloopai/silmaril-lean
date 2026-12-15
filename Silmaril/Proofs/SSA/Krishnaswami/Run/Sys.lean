module

public import Silmaril.SSA.Krishnaswami.Run.Sys.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Sys.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

namespace Sys

variable {St : Type*} (S : Sys St)

variable {S}

theorem Div.proof_unfold {s : St} (h : S.Div s) : S.bot s ∨ ∃ s', S.step s s' ∧ S.Div s' := by
  obtain ⟨I, hI, hstep⟩ := h
  rcases hstep s hI with h | ⟨s', hs, hI'⟩
  · exact Or.inl h
  · exact Or.inr ⟨s', hs, I, hI', hstep⟩

theorem Div.proof_of_step {s s' : St} (hs : S.step s s') (h : S.Div s') : S.Div s :=
  ⟨fun x => x = s ∨ S.Div x, Or.inl rfl, fun x hx => by
    rcases hx with rfl | hx
    · exact Or.inr ⟨s', hs, Or.inr h⟩
    · rcases hx.proof_unfold with hb | ⟨x', hx', hd⟩
      · exact Or.inl hb
      · exact Or.inr ⟨x', hx', Or.inr hd⟩⟩

theorem Inf.proof_unfold {s : St} (h : S.Inf s) :
    ∃ s₁ s₂, S.Reach s s₁ ∧ S.move s₁ true s₂ ∧ S.Inf s₂ := by
  obtain ⟨I, hI, hstep⟩ := h
  obtain ⟨s₁, s₂, hr, hm, hI'⟩ := hstep s hI
  exact ⟨s₁, s₂, hr, hm, I, hI', hstep⟩

theorem Inf.proof_of_reach {s s' : St} (hr : S.Reach s s') (h : S.Inf s') : S.Inf s :=
  ⟨fun x => S.Reach x s' ∨ S.Inf x, Or.inl hr, fun x hx => by
    rcases hx with hx | hx
    · obtain ⟨s₁, s₂, h1, h2, h3⟩ := h.proof_unfold
      exact ⟨s₁, s₂, hx.trans h1, h2, Or.inr h3⟩
    · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hx.proof_unfold
      exact ⟨s₁, s₂, h1, h2, Or.inr h3⟩⟩

theorem Inf.proof_of_move {s s' : St} (hm : S.move s true s') (h : S.Inf s') : S.Inf s :=
  Inf.proof_of_reach (Reach.move hm) h

section Two

variable {St' : Type*} {U : Sys St} {V : Sys St'} {R : St → St' → Prop}

theorem proof_reach_of (htr : ∀ u v u', R u v → U.tr u u' → ∃ v', V.Reach v v' ∧ R u' v') {u u' : St}
    {v : St'} (hR : R u v) (h : U.Reach u u') : ∃ v', V.Reach v v' ∧ R u' v' := by
  induction h with
  | refl => exact ⟨v, Reach.refl v, hR⟩
  | tail _ ht ih =>
    obtain ⟨v₁, hv₁, hR₁⟩ := ih
    obtain ⟨v₂, hv₂, hR₂⟩ := htr _ _ _ hR₁ ht
    exact ⟨v₂, hv₁.trans hv₂, hR₂⟩

theorem proof_div_of (hstep : ∀ u v u', R u v → U.step u u' → ∃ v', V.step v v' ∧ R u' v')
    (hbot : ∀ u v, R u v → U.bot u → V.bot v) {u : St} {v : St'} (hR : R u v) (h : U.Div u) :
    V.Div v :=
  ⟨fun v => ∃ u, R u v ∧ U.Div u, ⟨u, hR, h⟩, fun v ⟨u, hR, hd⟩ => by
    rcases hd.proof_unfold with hb | ⟨u', hs, hd'⟩
    · exact Or.inl (hbot u v hR hb)
    · obtain ⟨v', hv', hR'⟩ := hstep u v u' hR hs
      exact Or.inr ⟨v', hv', u', hR', hd'⟩⟩

theorem proof_inf_of (hreach : ∀ u v u', R u v → U.Reach u u' → ∃ v', V.Reach v v' ∧ R u' v')
    (hmove : ∀ u v u', R u v → U.move u true u' →
      ∃ v₁ v', V.Reach v v₁ ∧ V.move v₁ true v' ∧ R u' v')
    {u : St} {v : St'} (hR : R u v) (h : U.Inf u) : V.Inf v :=
  ⟨fun v => ∃ u, R u v ∧ U.Inf u, ⟨u, hR, h⟩, fun v ⟨u, hR, hi⟩ => by
    obtain ⟨u₁, u₂, hr, hm, hi'⟩ := hi.proof_unfold
    obtain ⟨v₁, hv₁, hR₁⟩ := hreach u v u₁ hR hr
    obtain ⟨v₁', v₂, hv₁', hv₂, hR₂⟩ := hmove u₁ v₁ u₂ hR₁ hm
    exact ⟨v₁', v₂, hv₁.trans hv₁', hv₂, u₂, hR₂, hi'⟩⟩

theorem proof_inf_of_weak (hreach : ∀ u v u', R u v → U.Reach u u' → ∃ v', V.Reach v v' ∧ R u' v')
    (hmove : ∀ u v u', R u v → U.move u true u' →
      ∃ v₁ v₂ v', V.Reach v v₁ ∧ V.move v₁ true v₂ ∧ V.Reach v₂ v' ∧ R u' v')
    {u : St} {v : St'} (hR : R u v) (h : U.Inf u) : V.Inf v :=
  ⟨fun v => ∃ u v', V.Reach v v' ∧ R u v' ∧ U.Inf u, ⟨u, v, Reach.refl v, hR, h⟩,
    fun v ⟨u, v', hv, hR, hi⟩ => by
      obtain ⟨u₁, u₂, hr, hm, hi'⟩ := hi.proof_unfold
      obtain ⟨v₁, hv₁, hR₁⟩ := hreach u v' u₁ hR hr
      obtain ⟨w₁, w₂, v₂, hw₁, hw₂, hv₂, hR₂⟩ := hmove u₁ v₁ u₂ hR₁ hm
      exact ⟨w₁, w₂, (hv.trans hv₁).trans hw₁, hw₂, u₂, v₂, hv₂, hR₂, hi'⟩⟩

end Two

namespace Sim

variable {St' : Type*} {U : Sys St} {V : Sys St'} {R : St → St' → Prop}

theorem proof_reach (hS : Sim U V R) {u u' : St} {v : St'} (hR : R u v) (h : U.Reach u u') :
    ∃ v', V.Reach v v' ∧ R u' v' :=
  proof_reach_of (fun u v u' hR ht => by
    rcases ht with hs | ⟨b, hm⟩
    · obtain ⟨v', hv', hR'⟩ := hS.step u v u' hR hs
      exact ⟨v', Reach.step hv', hR'⟩
    · obtain ⟨b', v', hv', -, hR'⟩ := hS.move u v b u' hR hm
      exact ⟨v', Reach.move hv', hR'⟩) hR h

theorem proof_inf (hS : Sim U V R) {u : St} {v : St'} (hR : R u v) (h : U.Inf u) : V.Inf v :=
  proof_inf_of (fun _ _ _ hR hr => hS.proof_reach hR hr) (fun u v u' hR hm => by
    obtain ⟨b', v', hv', hb, hR'⟩ := hS.move u v true u' hR hm
    rw [hb rfl] at hv'
    exact ⟨v, v', Reach.refl v, hv', hR'⟩) hR h

theorem proof_of_le {U V : Sys St} (hstep : ∀ s s', U.step s s' → V.step s s')
    (hmove : ∀ s b s', U.move s b s' → ∃ b', V.move s b' s' ∧ (b = true → b' = true))
    (hbot : ∀ s, U.bot s → V.bot s) : Sim U V Eq where
  step := fun u _ u' e hs => ⟨u', e ▸ hstep u u' hs, rfl⟩
  move := fun u _ b u' e hm => by
    obtain ⟨b', hm', hb⟩ := hmove u b u' hm
    exact ⟨b', u', e ▸ hm', hb, rfl⟩
  bot := fun u _ e hb => e ▸ hbot u hb

end Sim

end Sys

namespace Sys3

variable {St : Type*} (W : Sys3 St)

variable {W} {F : St → Prop}

theorem proof_apart_tr_iff {s s' : St} : (W.apart F).tr s s' ↔ W.joined.tr s s' := by
  constructor
  · rintro (h | ⟨acc, ⟨h, -⟩ | h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨acc, h⟩
  · rintro ((h | h) | ⟨acc, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨false, Or.inl ⟨h, fun e => by cases e⟩⟩
    · exact Or.inr ⟨acc, Or.inr h⟩

theorem proof_reach_apart_iff {s s' : St} : (W.apart F).Reach s s' ↔ W.joined.Reach s s' := by
  constructor
  · exact Sys.rtg_mono fun _ _ h => proof_apart_tr_iff.1 h
  · exact Sys.rtg_mono fun _ _ h => proof_apart_tr_iff.2 h

theorem proof_inf_apart_false_iff {s : St} :
    (W.apart fun _ => False).Inf s ↔ W.joined.Inf s := by
  constructor
  · exact Sys.proof_inf_of (R := Eq) (fun _ _ u' e hr => ⟨u', e ▸ proof_reach_apart_iff.1 hr, rfl⟩)
      (fun u _ u' e hm => by
        subst e
        rcases hm with ⟨-, hF⟩ | hm
        · exact (hF rfl).elim
        · exact ⟨u, u', Sys.Reach.refl u, hm, rfl⟩) rfl
  · exact Sys.proof_inf_of (R := Eq) (fun _ _ u' e hr => ⟨u', e ▸ proof_reach_apart_iff.2 hr, rfl⟩)
      (fun u _ u' e hm => by
        subst e
        exact ⟨u, u', Sys.Reach.refl u, Or.inr hm, rfl⟩) rfl

theorem proof_div_joined_of_infB {s : St} (h : W.InfB s) : W.joined.Div s := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨fun x => ∃ s₁ s₂, W.joined.SReach x s₁ ∧ W.b s₁ s₂ ∧ I s₂, hstep s hI, ?_⟩
  rintro x ⟨s₁, s₂, hr, hb, hI₂⟩
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x', hx, hr'⟩
  · exact Or.inr ⟨s₂, Or.inr hb, hstep s₂ hI₂⟩
  · exact Or.inr ⟨x', hx, s₁, s₂, hr', hb, hI₂⟩

theorem proof_div_cases (F : St → Prop) {s : St} (h : W.joined.Div s) :
    (∃ s', W.joined.SReach s s' ∧ (W.apart F).Div s') ∨
      (∃ s', W.joined.SReach s s' ∧ W.bot₂ s') ∨ W.InfB s := by
  by_cases hex : ∃ s', W.joined.SReach s s' ∧ ((W.apart F).Div s' ∨ W.bot₂ s')
  · obtain ⟨s', hr, hd | hb⟩ := hex
    · exact Or.inl ⟨s', hr, hd⟩
    · exact Or.inr (Or.inl ⟨s', hr, hb⟩)
  · refine Or.inr (Or.inr ⟨fun x => W.joined.Div x ∧
      ¬ ∃ s', W.joined.SReach x s' ∧ ((W.apart F).Div s' ∨ W.bot₂ s'), ⟨h, hex⟩, ?_⟩)
    rintro x ⟨hd, hno⟩
    -- some state that the steps of the first kind reach has no such step to a divergence
    refine Classical.byContradiction fun hcon => ?_
    refine hno ⟨x, Relation.ReflTransGen.refl, Or.inl ?_⟩
    refine ⟨fun y => W.joined.Div y ∧ Relation.ReflTransGen W.a x y,
      ⟨hd, Relation.ReflTransGen.refl⟩, ?_⟩
    rintro y ⟨hdy, hxy⟩
    have hxy' : W.joined.SReach x y := Sys.rtg_mono (fun _ _ h => Or.inl h) hxy
    refine Classical.byContradiction fun hny => ?_
    rw [not_or] at hny
    obtain ⟨hnb, hna⟩ := hny
    rcases hdy.proof_unfold with (hb | hb) | ⟨y', hy | hy, hdy'⟩
    · exact hnb hb
    · exact hno ⟨y, hxy', Or.inr hb⟩
    · exact hna ⟨y', hy, hdy', hxy.tail hy⟩
    · refine hcon ⟨y, y', hxy', hy, hdy', ?_⟩
      rintro ⟨s', hr, hs'⟩
      exact hno ⟨s', (hxy'.tail (Or.inr hy)).trans hr, hs'⟩

theorem proof_inf_apart_of_infB (hF : ∀ s s', F s → (W.a s s' ∨ W.b s s') → F s') {s : St} (hs : F s)
    (h : W.InfB s) : (W.apart F).Inf s := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨fun x => F x ∧ I x, ⟨hs, hI⟩, ?_⟩
  rintro x ⟨hFx, hIx⟩
  obtain ⟨s₁, s₂, hr, hb, hI₂⟩ := hstep x hIx
  have hF₁ : F s₁ := by
    clear hb
    induction hr with
    | refl => exact hFx
    | tail _ ht ih => exact hF _ _ ih ht
  refine ⟨s₁, s₂, proof_reach_apart_iff.2 (Sys.SReach.reach hr), Or.inl ⟨hb, fun _ => hF₁⟩,
    hF _ _ hF₁ (Or.inr hb), hI₂⟩

theorem proof_inf_apart_reach (hm : ∀ s s', ¬ W.m s true s') {s : St} (h : (W.apart F).Inf s) :
    ∃ s₁, W.joined.Reach s s₁ ∧ F s₁ ∧ (W.apart F).Inf s₁ := by
  obtain ⟨s₁, s₂, hr, hmv, hi⟩ := h.proof_unfold
  rcases hmv with ⟨hb, hF⟩ | hmv
  · exact ⟨s₁, proof_reach_apart_iff.1 hr, hF rfl,
      Sys.Inf.proof_of_move (S := W.apart F) (Or.inl ⟨hb, hF⟩) hi⟩
  · exact (hm _ _ hmv).elim

theorem proof_div_of_inf_apart (hF : ∀ s s', F s → (W.a s s' ∨ W.b s s') → F s')
    (hm : ∀ s acc s', F s → ¬ W.m s acc s') {s : St} (hs : F s) (h : (W.apart F).Inf s) :
    W.joined.Div s := by
  refine ⟨fun x => F x ∧ (W.apart F).Inf x, ⟨hs, h⟩, ?_⟩
  rintro x ⟨hFx, hi⟩
  obtain ⟨s₁, s₂, hr, hmv, hi₂⟩ := hi.proof_unfold
  have hi₁ : (W.apart F).Inf s₁ := Sys.Inf.proof_of_move hmv hi₂
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x', hx, hr'⟩
  · rcases hmv with ⟨hb, -⟩ | hmv
    · exact Or.inr ⟨s₂, Or.inr hb, hF _ _ hFx (Or.inr hb), hi₂⟩
    · exact (hm _ _ _ hFx hmv).elim
  · have hi' : (W.apart F).Inf x' := Sys.Inf.proof_of_reach hr' hi₁
    rcases hx with ha | ⟨acc, ⟨hb, -⟩ | hmv⟩
    · exact Or.inr ⟨x', Or.inl ha, hF _ _ hFx (Or.inl ha), hi'⟩
    · exact Or.inr ⟨x', Or.inr hb, hF _ _ hFx (Or.inr hb), hi'⟩
    · exact (hm _ _ _ hFx hmv).elim

end Sys3

end SSA
