module

public import Silmaril.Proofs.SSA.BasePreservation.CallDomain.Exhale

/-!
# Restrict the producer precondition and then restore the original statement

The unit exhale mentions the input predicate in the syntax. An ordinary
precondition strengthening alone does not change that term.
-/

public section

namespace SSA.BasePreservation.CallDomain.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A : sig.Ty} {l : sig.LTy} {L : LTyR (model N) Γ l} {ε : Fx}

private theorem restrictStatement {P T F : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)}
    {r : RTm (model N) (A :: Γ) l .reg} (h : T.Entails P) (he : HeapTypicality.Exact P)
    (d : Proven (.reg .part L (statement P Q r) (T.star F) ε)) :
    Proven (.reg .part L (statement T Q r) (T.star F) ε) ∧
      Proven (.eqReg L (statement P Q r) (statement T Q r) (T.star F)) := by
  refine tighten (v := .unit) (X := P.wk) (V := T.wk) (fun γ => h γ.1) ?_ ?_ ?_ d
  · intro γ w a p b q x y j k hp hq
    have eq : p = q := he γ hp hq
    cases eq
    exact ⟨rfl, join_cancel j k⟩
  · exact fun γ _ hp _ hq => he γ (h γ hp) (h γ hq)
  · exact fun _ _ ⟨p, f, hp, _, j⟩ => ⟨p, f, hp, trivial, j⟩

variable (s : Site N) (σ : Subst s.Γ Δ) {D : Assn (model N) Δ}

/-- A domain on which the producer can be retyped suffices. Its new grade may differ. -/
theorem localize (T : Assn (model N) Δ) (ht : T.Entails (s.P.substS σ)) (hd : D.Entails (T.star (s.F.substS σ)))
    (hc : Proven (.reg .tot (.arr s.A (freshExit (s.Q.substS σ.lift.lift)) .one) (s.c.subst σ) T ε))
    (hn : ε.nb) (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (compare s σ D) := by
  have hp : HeapTypicality.Exact (s.P.substS σ) := fun _ => s.exactPre _
  have hx : HeapTypicality.Exact T := fun γ _ h _ k => hp γ (ht γ h) (ht γ k)
  have hsub : (T.star (s.F.substS σ)).Entails (input s σ) :=
    fun γ _ ⟨p, f, a, b, j⟩ => ⟨p, f, ht γ a, b, j⟩
  simp only [Site.left, Site.right, subst, ctx, statement, RTm.subst, csubst, subst_skip, subst_ren_wk_lift] at hl hr
  obtain ⟨hr', eq⟩ := restrictStatement (Q := s.Q.substS σ.lift.lift) (r := s.r.subst σ.lift)
    ht hp (.conseq hr hsub)
  simp only [compare, statement, RTm.subst, csubst, subst_skip, subst_ren_wk_lift]
  refine .conseqEq (.transReg ?_ (.symmReg eq)) hd
  exact .replace (s.r.subst σ.lift) hc hn hx (subst_noChoice s.uniquePost σ)
    (fun x => ⟨x, rfl⟩) (.conseq hl hsub) hr'

/-- On each enabled environment we may keep the old exit as a typing premise
if it entails the new one. An empty frame propagates the domain to the exit. -/
theorem unchanged (hd : D.Entails (input s σ)) (hg : ∀ δ w, w ∈ D.sat δ → w ∉ (changed s σ).sat δ)
    (hc : Proven (subst (heapSubst N) s.produce σ))
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (compare s σ D) := by
  let T := (s.P.substS σ).and (enabled D)
  refine localize s σ T (fun _ _ h => h.1) ?_ ?_ s.nb hl hr
  · intro δ w hw
    obtain ⟨p, f, hp, hf, j⟩ := hd δ hw
    exact ⟨p, f, ⟨hp, w, hw⟩, hf, j⟩
  · simp only [Site.produce, subst, ctx, csubst] at hc
    have h := Der.frameReg hc ((enabled D).and .emp)
    refine .conseq (.narrowReg h (.arr ?_ (Fx.le_refl _))) ?_
    · rintro ⟨δ, x⟩ w ⟨q, _, hq, ⟨⟨u, hu⟩, rfl⟩, j⟩
      rw [join_func j (join_emp q)]
      exact Classical.byContradiction fun hn => hg δ u hu ⟨q, x, hq, hn⟩
    · exact fun _ w h => ⟨w, emp, h.1, ⟨h.2, rfl⟩, join_emp w⟩

theorem changed_iff (d : s.produce.Valid) (δ : (model N).env Δ) {p : Heap N}
    (hp : p ∈ (s.P.substS σ).sat δ) (w : Heap N) :
    w ∈ (changed s σ).sat δ ↔
      (∃ a : N, a ∈ supp δ ∧ a ∉ supp ((model N).substEnv σ δ)) ∧
        ¬ Live.Unbound s ((model N).substEnv σ δ) p := by
  have h (x : (model N).ty s.A) :
      ((freshExit s.Q).substS σ.lift).sat (δ, x) = (freshExit s.Q).sat ((model N).substEnv σ δ, x) := by
    change (freshExit s.Q).sat ((model N).substEnv σ.lift (δ, x)) = _
    rw [Model.substEnv_lift]
  have e : w ∉ (changed s σ).sat δ ↔
      ∀ x, (freshExit s.Q).sat ((model N).substEnv σ δ, x) = (freshExit (s.Q.substS σ.lift.lift)).sat (δ, x) := by
    constructor
    · intro hn x
      rw [← h]
      exact Set.Subset.antisymm (fun q hq => Classical.byContradiction fun hx => hn ⟨q, x, hq, hx⟩)
        (target_subset σ _)
    · rintro hh ⟨q, x, hq, hn⟩
      exact hn (hh x ▸ h x ▸ hq)
  rw [Live.fiber_iff s d σ δ hp] at e
  rw [← not_iff_not, e, not_and_or]
  simp only [not_not, not_exists, not_and, Finset.subset_iff]

theorem remaining_iff (hc : Proven (subst (heapSubst N) s.produce σ))
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) s.equation σ) ↔ Proven (remaining s σ) := by
  simp only [Site.equation, subst, csubst]
  constructor
  · exact fun h => .conseqEq h (fun _ _ a => a.1)
  · intro h
    have k := unchanged s σ (D := except (input s σ) (changed s σ)) (fun _ _ a => a.1)
      (fun _ _ a => a.2) hc hl hr
    refine .conseqEq (.orEq h k) (fun δ w hw => ?_)
    exact (Classical.em (w ∈ (changed s σ).sat δ)).imp (fun a => ⟨hw, a⟩) (fun a => ⟨hw, a⟩)

end SSA.BasePreservation.CallDomain.Proofs
