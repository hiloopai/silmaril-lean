module

public import Silmaril.Proofs.SSA.ReturningRecords.Compare
import Silmaril.SSA.BasePreservation.ValueExpansion.Thms

/-! At a fixed tag, the new payload is an existential witness. Rewrite
one actual on its equality graph, use the specialized equation, and hide
the payload. This never reindexes an equation on an unsupported name. -/

public section
namespace SSA.ReturningRecords.Proofs

open Ref SSA.Std BaseStructure BasePreservation HeapTypicality Conservativity.Sequential
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {A B : sig.Ty} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}

private theorem lift_type {r : Reg sig Γ l} (d : D N (.reg .part L (realize (model N) r) P Fx.none)) :
    D N (.reg .part (L.wk (A := B)) (realize (model N) r).wk P.wk Fx.none) := by
  rw [← embedded] at d ⊢
  have h := mono (R' := NoReplace) (Tightening.regular_reg d) (fun _ a => a.2)
  exact toDer (weaken (heapSubst N) (by simp [NoReplace]) (by simp [NoReplace]) (fun h => h rfl) h B)

private noncomputable def graph (P : Assn (model N) Γ) (v : ValTm Γ A) (u : ValTm (B :: Γ) A) :=
  P.wk.and (.eq v.wk u)

variable {r s : Reg sig (A :: Γ) l} {v : ValTm Γ A} {u : ValTm (B :: Γ) A}

private theorem spelled (r : Reg sig (A :: Γ) l) (v : ValTm Γ A) :
    (realize (model N) (r.subst₁ v)).wk (A := B) =
      (embed (model N) r.wk₁).subst₁ v.wk := by
  rw [RTm.wk, ← ren_real, LTm.ren_subst₁, ← embedded, LTm.subst₁, embed_subst]

private theorem cut (a : D N (.reg .part L (realize (model N) (r.subst₁ v)) P Fx.none)) :
    D N (.reg .part L.wk (realize (model N) (r.substTop u)) (graph P v u) Fx.none) ∧
    D N (.eqReg L.wk (realize (model N) (r.subst₁ v)).wk (realize (model N) (r.substTop u))
      (graph P v u)) := by
  have h := (lift_type (B := B) a).conseq (P' := graph P v u) (fun _ _ hw => hw.1)
  rw [spelled] at h ⊢
  rw [LTm.substTop_eq, ← embedded, LTm.subst₁, embed_subst]
  exact ValueExpansion.change_arg (w := u) (fun _ ⟨_, hw⟩ => hw.2) h

private theorem same_tree (r : Reg sig (A :: Γ) l) {γ : (model N).env Γ} {x : (model N).ty B}
    (h : (model N).val v.wk (γ, x) = (model N).val u (γ, x)) :
    (realize (model N) (r.substTop u)).den (γ, x) = (realize (model N) (r.subst₁ v)).den γ := by
  rw [Tm.wk, Model.val_ren, Model.renEnv_wk] at h
  simp only [LTm.substTop, LTm.subst₁, subst_real, RTm.den_subst, Model.substEnv_cons,
    Model.substEnv_id, h]
  rw [Model.substEnv_wk]

private theorem piece (h : Decides N (r.substTop u) (s.substTop u))
    (a : D N (.reg .part L (realize (model N) (r.subst₁ v)) P Fx.none))
    (b : D N (.reg .part L (realize (model N) (s.subst₁ v)) P Fx.none))
    (ret : ReturnsFrom (r.subst₁ v) P) (eq : Agrees (r.subst₁ v) (s.subst₁ v) P) :
    D N (.eqReg L (realize (model N) (r.subst₁ v)) (realize (model N) (s.subst₁ v))
      (graph P v u).ex) := by
  obtain ⟨dt, et⟩ := cut (u := u) a
  obtain ⟨du, eu⟩ := cut (u := u) b
  refine .exEq (et.transReg ((h dt du ?_ ?_).transReg eu.symmReg))
  · rintro ⟨γ,x⟩ ⟨w, hw, e⟩
    obtain ⟨p, hp, run⟩ := ret γ ⟨w, hw⟩
    refine ⟨p, ⟨hp, e⟩, ?_⟩
    rwa [same_tree r e]
  · rintro ⟨γ,x⟩ w ⟨hw, e⟩
    rw [same_tree r e, same_tree s e]
    exact eq γ w hw

private theorem finite_cover {X : Type} [Fintype X] (Q : X → Assn (model N) Γ)
    {t u : RTm (model N) Γ l .reg} (h : ∀ x, D N (.eqReg L t u (Q x)))
    (cover : ∀ γ w, w ∈ P.sat γ → ∃ x, w ∈ (Q x).sat γ) : D N (.eqReg L t u P) := by
  classical
  have union (F : Finset X) : ∃ R, D N (.eqReg L t u R) ∧ ∀ x ∈ F, (Q x).Entails R := by
    induction F using Finset.induction_on with
    | empty => exact ⟨.bot, .botEq _ _, by simp⟩
    | insert x _ _ ih =>
      obtain ⟨R, d, m⟩ := ih
      refine ⟨_, (h x).orEq d, ?_⟩
      intro y hy γ w hw
      rcases Finset.mem_insert.mp hy with rfl | e
      · exact .inl hw
      · exact .inr (m y e γ hw)
  obtain ⟨R, d, m⟩ := union Finset.univ
  refine d.conseqEq ?_
  intro γ w hw
  obtain ⟨x, hx⟩ := cover γ w hw
  exact m x (Finset.mem_univ _) γ hx

private theorem close_one (v : ValTm Γ A)
    (h : ∀ ⦃B⦄ (u : ValTm (B :: Γ) A), Exposed N u → Decides N (r.substTop u) (s.substTop u)) :
    Decides N (r.subst₁ v) (s.subst₁ v) := by
  intro L P a b ret eq
  let u (i : Tags A) : ValTm (payload A i :: Γ) A := build A i (.var .z)
  refine finite_cover (fun i => (graph P v (u i)).ex)
    (fun i => piece (h (u i) (exposed i _)) a b ret eq) ?_
  intro γ w hw
  obtain ⟨i, x, e⟩ := covers ((model N).val v γ)
  refine ⟨i, x, hw, ?_⟩
  change (model N).val v.wk (γ,x) = (model N).val (u i) (γ,x)
  rw [Tm.wk, Model.val_ren, Model.renEnv_wk]
  exact (e _ _ (by rw [Model.val_var]; rfl)).symm

theorem decides {r s : Reg sig Γ l} (hr : HeapProgram r) (hs : HeapProgram s) : Decides N r s := by
  let Q : ∀ ⦃Δ⦄, Subst Γ Δ → Prop := fun _ σ => Decides N (r.subst σ) (s.subst σ)
  have step : Splits N Q := by
    intro Δ A σ v h
    simp only [Q, ← LTm.subst_subst] at h ⊢
    exact close_one (r := r.subst σ) (s := s.subst σ) v h
  have d := eliminate Q step (fun _ _ c => canonical hr hs c) (Subst.id Γ)
  simpa only [Q, LTm.subst_id] using d

end SSA.ReturningRecords.Proofs
