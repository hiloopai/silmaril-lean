module

public import Silmaril.SSA.LocalDivergence.Relay.Snapshot.Defs

/-!
# A single capacity for an existential observation

Follow a finite prefix to a state with the desired observation and a recorded
budget, if such a state exists. Otherwise every reachable state with this
observation still has an absent budget. In either case the coinductive proof
can continue with a fixed capacity. Divergence uses only steps for this prefix.

The system and observation laws are Neel Krishnaswami's. See
NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.Snapshot

open Relation

variable {S T : Type*} {U : Sys S} {V : Sys T} {budget : S → Option Nat}
  {R : Nat → S → T → Prop} (h : Snapshot U V budget R) {s s' : S} {t : T} {k : Nat}

include h

private theorem stable_reach {n : Nat} (hr : U.Reach s s') (hs : budget s = some n) :
    budget s' = some n := by
  induction hr with
  | refl => exact hs
  | tail _ ht ih => exact h.stable ht ih

private theorem bound_back (hr : U.Reach s s') (hb : (budget s').getD 0 ≤ k) :
    (budget s).getD 0 ≤ k := by
  cases he : budget s with
  | none => exact Nat.zero_le _
  | some n => rwa [stable_reach h hr he] at hb

/-- Along a single run, a capacity for its last state covers every earlier state. -/
private theorem follow {r : S → S → Prop} {r' : T → T → Prop}
    (htr : ∀ a b, r a b → U.tr a b)
    (hf : ∀ a b v, (budget a).getD 0 ≤ k → (budget b).getD 0 ≤ k → R k a v →
      r a b → ∃ w, r' v w ∧ R k b w)
    (hr : ReflTransGen r s s') (hb : (budget s').getD 0 ≤ k) (ht : R k s t) :
    ∃ t', ReflTransGen r' t t' ∧ R k s' t' := by
  induction hr with
  | refl => exact ⟨t, .refl, ht⟩
  | tail _ hab ih =>
    have ha := bound_back h (ReflTransGen.single (htr _ _ hab)) hb
    obtain ⟨v, hv, hv'⟩ := ih ha
    obtain ⟨w, hw, hw'⟩ := hf _ _ _ ha hb hv' hab
    exact ⟨w, hv.tail hw, hw'⟩

theorem reach_of_bound (hk : 1 ≤ k) (hb : (budget s').getD 0 ≤ k)
    (ht : R k s t) (hr : U.Reach s s') : ∃ t', V.Reach t t' ∧ R k s' t' := by
  refine follow h (fun _ _ e => e) ?_ hr hb ht
  intro a b v ha hb' hv e
  rcases e with e | ⟨m, e⟩
  · obtain ⟨w, hw, hr'⟩ := h.step hk ha hb' hv e
    exact ⟨w, Or.inl hw, hr'⟩
  · obtain ⟨w, hw, hr'⟩ := h.move hk ha hb' hv e
    exact ⟨w, Or.inr ⟨m, hw⟩, hr'⟩

/-- After a suitable prefix, all states still showing the observation fit one capacity. -/
private theorem choose_bound {r : S → S → Prop} (htr : ∀ a b, r a b → U.tr a b)
    {P : S → Prop} (hs : P s) :
    ∃ a k, 1 ≤ k ∧ ReflTransGen r s a ∧ P a ∧
      ∀ z, ReflTransGen r a z → P z → (budget z).getD 0 ≤ k := by
  by_cases he : ∃ a n, ReflTransGen r s a ∧ P a ∧ budget a = some n
  · obtain ⟨a, n, hr, hp, hb⟩ := he
    refine ⟨a, max 1 n, Nat.le_max_left _ _, hr, hp, ?_⟩
    intro z hz _
    rw [stable_reach h (Sys.rtg_mono htr hz) hb]
    exact Nat.le_max_right _ _
  · refine ⟨s, 1, Nat.le_refl _, .refl, hs, ?_⟩
    intro z hz hp
    cases hb : budget z with
    | none => exact Nat.zero_le _
    | some n => exact (he ⟨z, n, hz, hp, hb⟩).elim

theorem div_bound (hd : U.Div s) :
    ∃ k, 1 ≤ k ∧ (budget s).getD 0 ≤ k ∧ ∀ t, R k s t → V.Div t := by
  obtain ⟨a, k, hk, hr, ha, hb⟩ := choose_bound h (r := U.step) (fun _ _ e => Or.inl e) hd
  have hba := hb a .refl ha
  refine ⟨k, hk, bound_back h (Sys.SReach.reach hr) hba, ?_⟩
  intro t ht
  obtain ⟨v, hv, hva⟩ :=
    follow h (fun _ _ e => Or.inl e) (fun _ _ _ => h.step hk) hr hba ht
  apply Sys.Div.of_sreach hv
  refine ⟨fun w => ∃ z, U.SReach a z ∧ U.Div z ∧ R k z w, ⟨a, .refl, ha, hva⟩, ?_⟩
  rintro w ⟨z, hz, hd', hzw⟩
  rcases hd'.unfold with hbot | ⟨z', e, hd''⟩
  · exact Or.inl (h.bot hk (hb z hz hd') hzw hbot)
  · have hz' := ReflTransGen.tail hz e
    obtain ⟨w', hw', hzw'⟩ := h.step hk (hb z hz hd') (hb z' hz' hd'') hzw e
    exact Or.inr ⟨w', hw', z', hz', hd'', hzw'⟩

theorem inf_bound (hi : U.Inf s) :
    ∃ k, 1 ≤ k ∧ (budget s).getD 0 ≤ k ∧ ∀ t, R k s t → V.Inf t := by
  obtain ⟨a, k, hk, hr, ha, hb⟩ := choose_bound h (fun _ _ e => e) hi
  have hba := hb a .refl ha
  refine ⟨k, hk, bound_back h hr hba, ?_⟩
  intro t ht
  obtain ⟨v, hv, hva⟩ := reach_of_bound h hk hba ht hr
  apply Sys.Inf.of_reach hv
  refine ⟨fun w => ∃ z, U.Reach a z ∧ U.Inf z ∧ R k z w, ⟨a, .refl _, ha, hva⟩, ?_⟩
  rintro w ⟨z, hz, hi', hzw⟩
  obtain ⟨u, z', hu, hm, hi''⟩ := hi'.unfold
  have hz' := (hz.trans hu).trans (Sys.Reach.move hm)
  have hbz' := hb z' hz' hi''
  have hbu := bound_back h (Sys.Reach.move hm) hbz'
  obtain ⟨v', hv', huv'⟩ := reach_of_bound h hk hbu hzw hu
  obtain ⟨w', hw', hzw'⟩ := h.move hk hbu hbz' huv' hm
  exact ⟨v', w', hv', hw', z', hz', hi'', hzw'⟩

end SSA.LocalDivergence.Relay.Proofs.Snapshot
