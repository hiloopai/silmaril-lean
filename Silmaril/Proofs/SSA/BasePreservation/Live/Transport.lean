module

public import Silmaril.Proofs.SSA.BasePreservation.Live.Outcomes

/-! Input-sensitive comparison of the old and new fresh exits.
An empty frame carries a pure fact about the input to the exit. -/

public section

namespace SSA.BasePreservation.Live.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig} (s : Site N)

theorem fiber_iff (d : s.produce.Valid) (σ : Subst s.Γ Δ) (δ : (model N).env Δ)
    {p : Heap N} (hp : p ∈ (s.P.substS σ).sat δ) :
    (∀ x, (freshExit s.Q).sat ((model N).substEnv σ δ, x) =
      (freshExit (s.Q.substS σ.lift.lift)).sat (δ, x)) ↔
      supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ) ∨ Unbound s ((model N).substEnv σ δ) p := by
  let γ := (model N).substEnv σ δ
  change p ∈ s.P.sat γ at hp
  constructor
  · intro e
    by_cases h : Unbound s γ p
    · exact .inr h
    refine .inl fun a had => Classical.byContradiction fun ha => ?_
    obtain ⟨x, q, hq⟩ := at_name s d hp ha
    have hl : a ∈ supp (x, q) := Classical.byContradiction fun hn => h ((unbound_iff s d hp ha hq).mpr hn)
    have hu := (freshExit_iff γ x q).mpr ⟨a, ha, hq⟩
    rw [e x] at hu
    obtain ⟨b, hb, hq'⟩ := (freshExit_iff δ x q).mp hu
    change q ∈ s.Q.sat ((model N).substEnv σ.lift.lift ((δ, b), x)) at hq'
    rw [Model.substEnv_lift, Model.substEnv_lift] at hq'
    have hu' := s.uniquePost.supp_le (y := b) hq' hl
    exact hb (Finset.mem_singleton.mp ((Finset.mem_union.mp hu').resolve_left ha) ▸ had)
  · intro h x
    refine Set.Subset.antisymm ?_ ?_
    · intro q hq
      apply freshExit_move σ δ x q _ hq
      intro a ha
      obtain ⟨hl, hv⟩ := Finset.mem_inter.mp ha
      rcases h with hs | hu
      · exact hs hv
      · obtain ⟨y, hy, hq'⟩ := (freshExit_iff γ x q).mp hq
        have hn := (unbound_iff s d hp hy hq').mp hu
        exact (Finset.mem_union.mp (s.uniquePost.supp_le (y := y) hq' hl)).resolve_right
          (fun he => hn (Finset.mem_singleton.mp he ▸ hl))
    · have hh := target_subset (Q := s.Q) σ (δ, x)
      change _ ⊆ (freshExit s.Q).sat ((model N).substEnv σ.lift (δ, x)) at hh
      rwa [Model.substEnv_lift] at hh

theorem exits_iff (d : s.produce.Valid) (σ : Subst s.Γ Δ) :
    (∀ δ, ((s.P.substS σ).sat δ).Nonempty → ∀ x,
      (freshExit s.Q).sat ((model N).substEnv σ δ, x) =
        (freshExit (s.Q.substS σ.lift.lift)).sat (δ, x)) ↔ ¬ Exposes s σ := by
  constructor
  · rintro e ⟨δ, p, a, hp, hd, ha, hu⟩
    exact ((fiber_iff s d σ δ hp).mp (e δ ⟨p, hp⟩)).elim (fun h => ha (h hd)) hu
  · rintro h δ ⟨p, hp⟩
    apply (fiber_iff s d σ δ hp).mpr
    by_cases hu : Unbound s ((model N).substEnv σ δ) p
    · exact .inr hu
    · exact .inl fun a hd => Classical.byContradiction fun ha => h ⟨δ, p, a, hp, hd, ha, hu⟩

theorem location_iff : ¬ Exposes s (Subst.ofRen (Ren.wk (A := Addr))) ↔ ReturnsUnbound s := by
  constructor
  · intro h γ p hp
    by_contra hn
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
    apply h
    refine ⟨(γ, a), p, a, ?_⟩
    rw [Model.substEnv_ofRen, Model.renEnv_wk, supp_cons γ (A := Addr), supp_name]
    exact ⟨hp, Finset.mem_union_right _ (Finset.mem_singleton_self _), ha, hn⟩
  · rintro h ⟨_, _, _, hp, _, _, hu⟩
    exact hu (h _ _ hp)

private noncomputable def occupied (P : Assn (model N) Δ) : Assn (model N) Δ :=
  (Assn.pure (fun δ => (P.sat δ).Nonempty)
    (fun π δ ⟨w, hw⟩ => ⟨π • w, P.smul_mem π δ w hw⟩)).and .emp

theorem retype (d : s.produce.Valid) (σ : Subst s.Γ Δ) (hn : ¬ Exposes s σ)
    (h : Proven (subst (heapSubst N) s.produce σ)) : Proven (s.target σ s.ε₀) := by
  simp only [Site.produce, subst, ctx, csubst] at h
  let P := s.P.substS σ
  have hf := h.frameReg (occupied P)
  refine .conseq (.narrowReg hf (.arr ?_ (Fx.le_refl _))) ?_
  · rintro ⟨δ, x⟩ w ⟨q, _, hq, ⟨hp, rfl⟩, hj⟩
    obtain rfl := join_func hj (join_emp q)
    change w ∈ (freshExit s.Q).sat ((model N).substEnv σ.lift (δ, x)) at hq
    rwa [Model.substEnv_lift, (exits_iff s d σ).mpr hn δ hp x] at hq
  · exact fun _ w hw => ⟨w, emp, hw, ⟨⟨w, hw⟩, rfl⟩, join_emp w⟩

end SSA.BasePreservation.Live.Proofs
