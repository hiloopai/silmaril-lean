module

public import Silmaril.SSA.BaseStructure.Standard.Footprints.Thms
public import Silmaril.SSA.BasePreservation.Escape.Test.Thms
public import Silmaril.SSA.BasePreservation.Coarse.Thms

/-! Recheck the escaping producer that needs both rules. Reuse the round trip
at its empty-heap exit, then check the escaping part with the ordinary rules.
Adapts the generator and address substitution in Silmaril's Escape.Test. -/

public section

namespace SSA.BaseStructure.Standard.Proofs.Footprints

open Ref Nom SSA.Std BasePreservation Escape Standard.Footprints SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ Θ : Ctx sig}

private theorem cell_subst (σ : Subst (Addr :: Γ) Δ) :
    (Invariant.cell N).substS σ = pt (σ .z) (numT 0) := by
  refine Assn.ext fun δ => ?_
  change (pt (.var .z) (numT 0)).sat ((model N).substEnv σ δ) = _
  ext w
  simp only [pt, Set.mem_ofPred_eq, val_numT, ← Model.val_subst, Tm.subst, Tm.up_pure]

private theorem same (σ : Subst (Addr :: Γ) Δ) (τ : Subst (Addr :: Θ) Δ) (e : σ .z = τ .z) :
    ((Invariant.receiver N).ssubst (Invariant.dispose N)).subst σ =
      ((Invariant.receiver N).ssubst (Invariant.dispose N)).subst τ := by
  simp only [ssubst_subst, Invariant.receiver, Invariant.dispose, RTm.subst, Tm.subst, csubst,
    cell_subst, Subst.lift, e]
  rfl

private theorem trip :
    Checked (.reg .tot (Invariant.emptyExit N) ((Invariant.receiver N (Γ := Γ)).ssubst (Invariant.dispose N))
      (Invariant.cell N) Fx.detNb) := by
  refine .region ?_ ?_
  · intro γ a w hw
    subst w
    exact ⟨supp_subset (fun _ _ => Subsingleton.elim _ _),
      by rw [NomSepAlg.supp_emp]; exact Finset.empty_subset _⟩
  · intro Δ σ
    let τ := (Subst.id Δ).cons (σ .z)
    have d := der_single (heapSubst N) (Invariant.substituted (Γ := Δ) (N := N)) rfl (σ .z)
    change Proven (.reg .tot ((Invariant.emptyExit N).substS τ)
      (((Invariant.receiver N).ssubst (Invariant.dispose N)).subst τ) ((Invariant.cell N).substS τ) Fx.detNb) at d
    rw [same σ τ rfl, cell_subst]
    rw [cell_subst] at d
    exact d

private theorem generate :
    Checked (.lab .tot (Test.exit N) (Test.generate N (Γ := Γ)) (.arr .unit .emp Fx.detNb)) := by
  apply Checked.of_heap
  refine .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb) trivial
    (.subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both Fx.one) trivial ?_
      (Fx.le_both (Fx.le_refl _) (Fx.one_le _)))
  refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.one) trivial
    (.conseq trivial (.app trivial (.stoup trivial) (.var .z) (Fx.one_le _)) ?_)
  rintro ⟨⟨γ, b⟩, x⟩ w ⟨hw, hx⟩
  change w ∈ (Test.exit N).at γ ((model N).val (Γ := Addr :: .unit :: Γ) (.var .z) ((γ, b), x))
  simp only [Model.val, Model.var]
  apply (Test.exit_at γ x w).mpr
  change Disjoint (supp (𝔸 := N) (show N from x)) (supp ((γ, b) : (model N).env (.unit :: Γ))) at hx
  rw [supp_name, supp_cons, Finset.disjoint_singleton_left] at hx
  exact ⟨fun h => hx (Finset.mem_union_left _ h), hw⟩

theorem issue :
    Checked (.reg .tot (Test.exit N) (Test.issue N (Γ := Γ)) (Invariant.cell N) Fx.detNb) := by
  have h := Checked.step (Step.thenReg (trip (N := N) (Γ := Γ)) Fx.detNb) trivial
  refine Checked.step (.sletReg generate (Checked.step (.subEffectReg
    (Checked.step (.narrowReg h (.arr (fun _ _ hw => hw) ?_)) trivial) ?_) trivial)) trivial
  · exact ⟨fun h => h.2, fun h => h.2, fun h => h.2⟩
  · exact Fx.le_both (Fx.le_refl _) (Fx.le_refl _)

theorem no_producer (γ : (model N).env (Addr :: Γ)) :
    ¬ Producer (returnedName N _) (Test.issue N (Γ := Γ)) (Invariant.cell N) := by
  intro p
  cases p with
  | block h => cases h
  | heap h hn =>
    exact Test.needs_transfer (E := HeapTypicality.effects N) γ .tot _ hn
      (mono h fun b hb he => by cases he; exact hb)

theorem no_coarse (m : Mode) (ε : Fx) :
    ¬ Checked (.reg m (.arr Coarse.Data (freshExit (Weakening.result N)) .one) (Coarse.issue N []) .emp ε) := by
  intro d
  let σ := Subst.ofRen (Ren.wk (Γ := []) (A := Addr))
  have hp : Owned (Assn.emp (I := model N) (Γ := [])) := Owned.of_exact (fun _ _ a _ b => a.trans b.symm)
  have h := refine_exit σ hp d
  obtain ⟨a⟩ := Infinite.nonempty N
  have hv := Coarse.visible σ h ((), a)
  rw [supp_cons (I := model N) (Γ := []) (A := Addr) () a, supp_name] at hv
  exact Finset.notMem_empty a (hv ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _))

end SSA.BaseStructure.Standard.Proofs.Footprints
