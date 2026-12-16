module

public import Silmaril.SSA.ReplaceFailure.Defs

/-! Removing the coarse observation at a permissive exit lets a fresh
cell round trip cancel. -/

@[expose] public noncomputable section
namespace SSA.ReplaceFailure.Proofs
open Ref Nom SepAlg BaseStructure
variable {Γ Δ : Ctx S} {P : Assn I Γ}
abbrev allU : LTyR I Γ (.arr U) := .arr U .top .one
abbrev zeroU : LTyR I Γ (.arr U) := .arr U .emp .one
abbrev erase (P : Assn I Γ) : Reg Γ U := .exhale U P.wk done
abbrev watch (P : Assn I Γ) : Reg Γ U := .observe U .top (erase P.wk)

theorem exact_cell (v : Tm S .pure Γ V) : HeapTypicality.Exact (cell v) := by
  rintro γ _ ⟨a, h, rfl⟩ _ ⟨b, k, rfl⟩
  cases h.symm.trans k
  rfl

theorem determine (h : HeapTypicality.Exact P) : ∀ γ, ((P.wk (A := U)).fam γ).Determinate := by
  intro γ w p u q v x y hj hh hu hv
  cases h γ hu hv
  exact ⟨rfl, join_cancel hj hh⟩

theorem stop (P : Assn I Γ) : Der sg E (.reg .part allU done P Fx.one) :=
  (Der.app (L := allU) .stoup .unit (Fx.one_le _)).conseq (fun _ _ _ => trivial)

theorem erase_type (h : HeapTypicality.Exact P) :
    Der sg E (.reg .part allU (erase P) (P.star .top) (Fx.detNb.both Fx.one)) :=
  .exhale (𝓔 := E) (ε := Fx.one) .unit (determine h) (stop _)

theorem see_type (h : HeapTypicality.Exact P) :
    Der sg E (.reg .part allU (watch P) P (Fx.one.both (Fx.detNb.both Fx.one))) := by
  refine .conseq (.observe (𝓔 := E) (ε := Fx.detNb.both Fx.one) (F := P)
    .unit (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ?_) (fun _ w hw => ⟨emp, w, trivial, hw, join_comm (join_emp _)⟩)
  refine .conseq (erase_type (P := P.wk) (fun γ => h γ.1)) ?_
  rintro _ _ ⟨⟨p, q, _, hq, j⟩, _⟩
  exact ⟨q, p, hq, trivial, join_comm j⟩

theorem see_drop (h : HeapTypicality.Exact P) :
    Der sg E (.eqReg allU (watch P) (erase P) P) := by
  have hd := Der.conseq (P' := P) (erase_type h) (fun _ w hw => ⟨w, emp, hw, trivial, join_emp _⟩)
  have e : (erase (P.wk (A := U))).subst₁ .unit = erase P := by
    simp only [erase, done, RTm.exit, RTm.subst₁, RTm.subst, Tm.subst]
    congr 1
    refine Assn.ext fun ⟨γ, a⟩ => ?_
    simp only [Assn.substS, Assn.map]
    rw [Model.substEnv_lift, Model.substEnv_cons, Model.substEnv_id]
    rfl
  rw [← e] at hd ⊢
  exact .observeLaw .unit _ (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ w _ => ⟨w, emp, trivial, trivial, join_emp _⟩) (see_type h) hd

theorem probe_type (h : HeapTypicality.Exact P) :
    Der sg E (.reg .part allU (probe P) .emp Fx.none) := by
  have t := see_type (P := P.wk (A := U)) (fun γ => h γ.1)
  refine .subEffectReg (.inhale (𝓔 := E) (ε := Fx.one.both (Fx.detNb.both Fx.one)) (.conseq t ?_))
    (Fx.le_none _)
  rintro _ w ⟨p, _, hp, rfl, j⟩
  rwa [join_func j (join_emp p)]

abbrev freshCell : Assn I (N :: Γ) := cell (Weakening.ptr .z)

theorem available : (freshCell (Γ := Γ)).wk (A := U) |>.AvailNu := by
  intro γ w x _ h
  refine ⟨.unit, Heap.single x (.num 0), ⟨x, ?_, rfl⟩, _, Heap.join_single (fun hx => h (Heap.dom_subset_supp w hx)) _⟩
  rw [Weakening.val_ptr]
  simp only [Model.var]

theorem fresh_cancel : Der sg E (.eqReg allU (.new (probe (freshCell (Γ := Γ)))) done .emp) := by
  let C := (freshCell (Γ := Γ)).wk (A := U)
  have hc : HeapTypicality.Exact C := fun γ => exact_cell _ γ.1
  let F : Assn I (N :: Γ) := Assn.emp.and Assn.fresh
  have inc : (C.star F.wk).Entails C := by
    rintro _ w ⟨p, _, hp, ⟨rfl, _⟩, j⟩
    rwa [join_func j (join_emp p)]
  have eq := Der.congInhale (L := allU) (F := F) ((see_drop hc).conseqEq inc)
  refine .transReg (.congNew (L := allU) (P := .emp) eq) ?_
  have hd := Der.conseq (P' := C.star F.wk) (erase_type hc)
    (fun γ w hw => ⟨w, emp, inc γ hw, trivial, join_emp _⟩)
  have t := Der.new (Γ := Γ) (Sg := sg) (𝓔 := E) (L := allU) (P := .emp) (ε := Fx.none.both (Fx.detNb.both Fx.one))
    (Der.inhale (Sg := sg) (P := C) (F := F) (𝓔 := E) (L := allU) (ε := Fx.detNb.both Fx.one) hd)
  exact Der.newInhaleExhale done available (determine hc) t (stop _)

end SSA.ReplaceFailure.Proofs
