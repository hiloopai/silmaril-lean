module

public import Silmaril.Proofs.SSA.BasePreservation.CallDomain.Core

/-! Refine the obstruction extracted by Escape. All three original
premises of the reduced site still admit arbitrary substitution. -/

public section

namespace SSA.BasePreservation.CallDomain.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {j : Site.J N}

private theorem term_id {l : sig.LTy} {k : sig.CTy} (r : RTm (model N) Γ l k) :
    r.subst (Subst.id Γ) = r := by
  induction r <;> simp_all [RTm.subst, Subst.lift_id, Tm.subst_id, Assn.substS_id]

theorem original (h : Proven (subst (heapSubst N) j (Subst.id _))) : Proven j := by
  cases j <;> simp only [subst, ctx, LTyR.substS_id, Assn.substS_id, term_id] at h <;> exact h

private theorem atSite (s : Site N) (A : sig.Ty)
    (hc : ∀ {Δ} (σ : Subst s.Γ Δ), Proven (subst (heapSubst N) s.produce σ))
    (hl : ∀ {Δ} (σ : Subst s.Γ Δ), Proven (subst (heapSubst N) s.left σ))
    (hr : ∀ {Δ} (σ : Subst s.Γ Δ), Proven (subst (heapSubst N) s.right σ))
    (failed : ¬ Proven (wk A s.equation)) :
    ∃ o : Obstruction N, o.site = s ∧ o.added = A := by
  let σ := Subst.ofRen (Ren.wk (Γ := s.Γ) (A := A))
  have impossible (ε : Fx) (hb : ε.nb) (t : Proven (s.target σ ε)) : False :=
    failed (wk_subst s.equation A ▸ s.reapply σ t hb (hl σ) (hr σ))
  have clash : Collision s.Q σ := Classical.byContradiction fun hn =>
    impossible _ s.nb (s.retype σ hn (hc σ))
  have noCert : ¬ Producer s.Q s.c s.P := by
    intro h
    obtain ⟨ε, hb, ht⟩ := producer_exit σ s.exactPre h
    exact impossible ε hb ht
  have before : Proven s.equation := .replace s.r (original (j := s.produce) (hc _)) s.nb
    s.exactPre s.uniquePost (fun x => ⟨x, rfl⟩) (original (j := s.left) (hl _)) (original (j := s.right) (hr _))
  exact ⟨⟨s, A, hc, hl, hr, before, failed, clash, impossible, noCert⟩, rfl, rfl⟩

theorem reduce (o : Obstruction N) :
    ∃ t : Obstruction N, t.site = core o.site ∧ t.added = o.added ∧ AlwaysLive t.site := by
  have hv := (Live.obstruction o).1
  have hm {Δ} (σ : Subst o.site.Γ Δ) := core_premises o.site σ (o.produce σ) (o.left σ) (o.right σ)
  have failed : ¬ Proven (wk o.added (core o.site).equation) := by
    let σ := Subst.ofRen (Ren.wk (Γ := o.site.Γ) (A := o.added))
    rw [← wk_subst]
    intro h
    have k := (remaining_iff (core o.site) σ (hm σ).1 (hm σ).2.1 (hm σ).2.2).mp h
    have e := (core_test o.site σ hv (o.produce σ) (o.left σ) (o.right σ)).mpr k
    exact o.after (wk_subst o.site.equation o.added ▸ e)
  obtain ⟨t, ht, ha⟩ := atSite (core o.site) o.added
    (fun σ => (hm σ).1) (fun σ => (hm σ).2.1) (fun σ => (hm σ).2.2) failed
  refine ⟨t, ht, ha, ?_⟩
  rw [ht]
  exact fun γ p hp => ((core_iff _ hv γ p).mp hp).2

theorem weakening_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      ¬ ∃ o : Obstruction N, AlwaysLive o.site := by
  rw [Escape.weakening_iff]
  refine ⟨fun h ⟨o, _⟩ => h ⟨o⟩, fun h ⟨o⟩ => ?_⟩
  obtain ⟨t, _, _, ht⟩ := reduce o
  exact h ⟨t, ht⟩

theorem failure (d : Proven j) (A : sig.Ty) (bad : ¬ Proven (wk A j)) :
    ∃ o : Obstruction N, AlwaysLive o.site ∧
      let σ := Subst.ofRen (Ren.wk (Γ := o.site.Γ) (A := o.added))
      ¬ Proven (remaining o.site σ) ∧ ∃ δ w, w ∈ ((input o.site σ).and (changed o.site σ)).sat δ := by
  obtain ⟨p⟩ := obstruction_of_failure d A bad
  obtain ⟨o, _, _, ho⟩ := reduce p
  refine ⟨o, ho, ?_⟩
  intro σ
  have no : ¬ Proven (remaining o.site σ) := fun h =>
    o.after (wk_subst o.site.equation o.added ▸ (remaining_iff o.site σ (o.produce σ) (o.left σ) (o.right σ)).mpr h)
  refine ⟨no, Classical.byContradiction fun hn => ?_⟩
  exact no (.conseqEq (.botEq _ _) (fun δ w hw => (hn ⟨δ, w, hw⟩).elim))

end SSA.BasePreservation.CallDomain.Proofs
