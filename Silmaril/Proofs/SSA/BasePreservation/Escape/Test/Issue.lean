module

public import Silmaril.SSA.BasePreservation.Escape.Test.Defs

/-! Retype a producer with a private result using generation in the target context. -/

public section
noncomputable section

namespace SSA.BasePreservation.Escape.Test.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ Θ : Ctx sig}

private theorem returned (γ : (model N).env Γ) (y x : N) (w : Heap N) :
    w ∈ (returnedName N Γ).sat ((γ, y), x) ↔ x = y ∧ w = emp := by
  change x = (model N).val (Γ := Addr :: Γ) (.var .z) (γ, y) ∧ w = emp ↔ _
  simp only [Model.val, Model.var]

theorem exit_at (γ : (model N).env Γ) (x : N) (w : Heap N) :
    w ∈ (exit N).at γ x ↔ x ∉ supp γ ∧ w = emp := by
  change w ∈ (freshExit (returnedName N Γ)).sat (γ, x) ↔ _
  rw [freshExit_iff]
  constructor
  · rintro ⟨y, hy, hw⟩
    obtain ⟨e, he⟩ := (returned γ y x w).mp hw
    exact ⟨e.symm ▸ hy, he⟩
  · exact fun h => ⟨x, h.1, (returned γ x x w).mpr ⟨rfl, h.2⟩⟩

theorem collides (γ : (model N).env Γ) :
    Collision (returnedName N Γ) (Subst.ofRen (Ren.wk (A := Addr))) := by
  by_contra hn
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  have h := hidden_iff.mpr hn γ x emp ((exit_at γ x emp).mpr ⟨hx, rfl⟩)
  apply hx
  apply h
  change x ∈ supp (𝔸 := N) (x, (emp : Heap N))
  rw [supp_prod, supp_name]
  exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

theorem generate_total :
    Proven (.lab .tot (exit N) (generate N (Γ := Γ)) (.arr .unit .emp Fx.detNb)) := by
  refine .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb)
    (.subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both Fx.one) ?_ ⟨False.elim, fun _ => ⟨trivial, trivial⟩,
      fun _ => ⟨trivial, trivial⟩⟩)
  refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.one)
    (.conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_)
  rintro ⟨⟨γ, b⟩, x⟩ w ⟨hw, hx⟩
  change w ∈ (exit N).at γ ((model N).val (Γ := Addr :: .unit :: Γ) (.var .z) ((γ, b), x))
  simp only [Model.val, Model.var]
  apply (exit_at γ x w).mpr
  change Disjoint (supp (𝔸 := N) (show N from x)) (supp ((γ, b) : (model N).env (.unit :: Γ))) at hx
  rw [supp_name, supp_cons, Finset.disjoint_singleton_left] at hx
  exact ⟨fun h => hx (Finset.mem_union_left _ h), hw⟩

theorem total :
    Proven (.reg .tot (exit N) (issue N (Γ := Γ)) (Invariant.cell N) Fx.detNb) := by
  have h := Der.thenReg (Invariant.substituted (N := N) (Γ := Γ)) Fx.detNb
  refine .sletReg generate_total (.subEffectReg (.narrowReg h (.arr (fun _ _ hw => hw) ?_)) ?_)
  · exact ⟨fun h => h.2, fun h => h.2, fun h => h.2⟩
  · exact ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

private theorem cell_subst (σ : Subst (Addr :: Γ) Δ) :
    (Invariant.cell N).substS σ = pt (σ .z) (numT 0) := by
  refine Assn.ext fun δ => ?_
  change (pt (.var .z) (numT 0)).sat ((model N).substEnv σ δ) = _
  ext w
  simp only [pt, Set.mem_ofPred_eq, val_numT, ← Model.val_subst, Tm.subst, Tm.up_pure]

private theorem returned_subst (σ : Subst Γ Δ) :
    (returnedName N Γ).substS σ.lift.lift = returnedName N Δ := by
  refine Assn.ext fun ⟨⟨δ, y⟩, x⟩ => ?_
  change (returnedName N Γ).sat ((model N).substEnv σ.lift.lift ((δ, y), x)) = _
  rw [Model.substEnv_lift, Model.substEnv_lift]
  exact Set.ext fun w => (returned _ y x w).trans (returned δ y x w).symm

private theorem issue_subst (σ : Subst (Addr :: Γ) Δ) (τ : Subst (Addr :: Θ) Δ)
    (eq : σ .z = τ .z) : (issue N).subst σ = (issue N).subst τ := by
  simp only [issue, RTm.subst, ssubst_subst, Invariant.receiver, Invariant.dispose, generate,
    Tm.subst, csubst, cell_subst, Subst.lift, eq]
  rfl

theorem target_total (σ : Subst (Addr :: Γ) Δ) :
    Proven (.reg .tot (exit N) ((issue N).subst σ) ((Invariant.cell N).substS σ) Fx.detNb) := by
  let τ := (Subst.id Δ).cons (σ .z)
  have h := der_single (heapSubst N) (total (Γ := Δ) (N := N)) rfl (σ .z)
  have hs : ¬ Collision (returnedName N (Addr :: Δ)) τ := by
    rintro ⟨δ, _, _, _, _, _, he, ha⟩
    apply ha
    rw [Model.substEnv_cons, Model.substEnv_id, supp_cons]
    exact Finset.mem_union_left _ he
  have unique : NoChoice (returnedName N (Addr :: Δ)) :=
    ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm, fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩
  have e := (commute_iff unique τ).mpr hs
  rw [returned_subst] at e
  change Proven (.reg .tot ((exit N).substS τ) ((issue N).subst τ) ((Invariant.cell N).substS τ) Fx.detNb) at h
  simp only [exit, csubst, e, cell_subst] at h
  rw [issue_subst σ τ rfl, cell_subst]
  exact h

private abbrev forward : RTm (model N) (Addr :: Γ) (.arr Addr) .reg :=
  .app .stoup (.var .z)

private theorem compare {P : Assn (model N) Γ} {c : RTm (model N) Γ (.arr Addr) .reg}
    (hp : HeapTypicality.Exact P) (h : Proven (.reg .tot (exit N) c P Fx.detNb)) :
    Proven (.eqReg (exit N) (.slet (.lam forward) c) (statement P (returnedName N Γ) forward) P) := by
  have label : Proven (.lab .part (exit N (Γ := Γ)) (.lam forward) (exit N)) := by
    refine Der.lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one)
      (.conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_)
    rintro ⟨γ, x⟩ w hw
    change w ∈ (exit N).at γ ((model N).val (Γ := Addr :: Γ) (.var .z) (γ, x))
    simp only [Model.val, Model.var]
    exact hw
  have hl := Der.sletReg label (.forgetReg h)
  have hr : Proven (.reg .part (exit N) (statement P (returnedName N Γ) forward)
      (P.star .emp) (Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one)))) := by
    refine Der.exhale (𝓔 := HeapTypicality.effects N) (F := .emp)
      (ε := Fx.detNb.both (Fx.none.both Fx.one)) .unit ?_ ?_
    · intro γ w p u q v x y hj hk hu hv
      have e : u = v := hp γ hu hv
      cases e
      exact ⟨rfl, join_cancel hj hk⟩
    refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both Fx.one)
      (.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ?_)
    refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
    rintro ⟨⟨⟨γ, b⟩, y⟩, x⟩ w ⟨p, q, hq, ⟨⟨rfl, _⟩, hy⟩, hj⟩
    rw [join_func hj (join_emp p)]
    change p ∈ (exit N).at γ ((model N).val (Γ := Addr :: Addr :: .unit :: Γ) (.var .z) (((γ, b), y), x))
    simp only [Model.val, Model.var]
    change p ∈ (returnedName N Γ).sat ((model N).renEnv Ren.wk.lift.lift (((γ, b), y), x)) at hq
    rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk] at hq
    change Disjoint (supp (𝔸 := N) (show N from y)) (supp ((γ, b) : (model N).env (.unit :: Γ))) at hy
    rw [supp_name, supp_cons, Finset.disjoint_singleton_left] at hy
    exact (freshExit_iff γ x p).mpr ⟨y, fun ha => hy (Finset.mem_union_left _ ha), hq⟩
  rw [← SSA.Std.star_emp P] at hl
  have unique : NoChoice (returnedName N Γ) :=
    ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm, fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩
  have e := Der.replace forward h trivial hp unique (fun x => ⟨x, rfl⟩) hl hr
  rwa [SSA.Std.star_emp] at e

theorem replacement : Proven (equation N (Γ := Γ)) :=
  compare (fun _ _ h _ k => h.trans k.symm) total

theorem replacement_subst (σ : Subst (Addr :: Γ) Δ) :
    Proven (subst (heapSubst N) (equation N) σ) := by
  have e := compare (P := (Invariant.cell N).substS σ) (fun _ _ h _ k => h.trans k.symm) (target_total (N := N) σ)
  have sub : SubD ((exit N).substS σ) (exit N) := by
    simp only [exit, csubst]
    rw [← returned_subst (N := N) σ]
    exact .arr (target_subset σ) (Fx.le_refl _)
  have h := Der.narrowEq e sub
  simp only [subst, equation, statement, RTm.subst, csubst, subst_skip, subst_ren_wk_lift, returned_subst]
  exact h

end SSA.BasePreservation.Escape.Test.Proofs
