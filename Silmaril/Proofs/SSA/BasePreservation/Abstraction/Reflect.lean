module

public import Silmaril.Proofs.SSA.BasePreservation.Abstraction.Constant
import Silmaril.SSA.RuleCorrespondence.Control

/-! Apply the two labels to an actual parameter and eliminate both
applications. In the open context, the actual is the newest variable. -/

public section

namespace SSA.BasePreservation.Abstraction.Proofs
open Ref Nom SSA.Std Escape BaseStructure
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {A : sig.Ty} {P : Assn (model N) (A :: Γ)}
  {r t : RTm (model N) (A :: Γ) l .reg} {φ : Fx} {m : Mode}

theorem specialize (e : Proven (.eqLab L (.lam r) (.lam t) (.arr A P φ))) (v : Tm sig .pure Γ A) :
    Proven (.eqReg L (r.subst₁ v) (t.subst₁ v) (P.subst v)) := by
  have q := Der.congApp (v := v) (v' := v) e (fun _ => rfl)
  obtain ⟨dr, dt⟩ := Endpoints.region (S := specs N) (fun _ _ _ _ a => a) q
  have a := (RootBeta.ValueStep.contract (.arrow r v) dr).2
  have b := (RootBeta.ValueStep.contract (.arrow t v) dt).2
  exact .transReg (.symmReg a) (.transReg q b)

private theorem identity (r : RTm (model N) (A :: Γ) l .reg) :
    (r.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = r := by
  rw [RTm.subst₁, ← subst_ofRen, subst_subst, ← Subst.lift_ofRen, Subst.lift_comp_cons, Subst.comp_id]
  have eq : (Subst.ofRen Ren.wk).cons (.var .z) = Subst.id (A :: Γ) := by
    funext X x
    cases x <;> rfl
  rw [eq, RuleCorrespondence.subst_identity]

theorem reflect (h : Proven (wk A (.eqLab L (.lam r) (.lam t) (.arr A P φ)))) :
    Proven (.eqReg L.wk r t P) := by
  simp only [wk, RTm.wk, RTm.ren] at h
  have q := specialize h (.var .z)
  rw [identity, identity] at q
  refine .conseqEq q ?_
  rintro ⟨γ, a⟩ w hw
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using hw

theorem reflect_type (h : Proven (wk A (.lab m L (.lam r) (.arr A P φ)))) :
    Proven (.reg m L.wk r P φ) := by
  simp only [wk, RTm.wk, RTm.ren] at h
  have q := RootBeta.apply_lam h (.var .z)
  rw [identity] at q
  refine .conseq q ?_
  rintro ⟨γ, a⟩ w hw
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using hw

variable {Q : Assn (model N) (A :: Γ)}

private theorem entry (he : Q.Entails P) :
    SubD ((LTyR.arr A P φ).substS (Subst.ofRen (Ren.wk (A := A))))
      (.arr A (Q.wk.and (Assn.eqTop (.var .z))) φ) := by
  rw [LTyR.substS_ofRen, ← LTyR.wk_eq_ren]
  refine .arr ?_ (Fx.le_refl _)
  rintro ⟨⟨γ, a⟩, b⟩ w ⟨hw, hv⟩
  simp only [Assn.eqTop, Assn.pure, Set.mem_ofPred_eq, Model.val, Model.var] at hv
  change w ∈ P.sat (γ, b)
  rw [hv]
  exact he (γ, a) hw

private theorem retains (vis : ∀ γ a, (Q.sat (γ, a)).Nonempty → supp (𝔸 := N) a ⊆ supp γ) :
    ∀ δ x, ((LTyR.arr A (Q.wk.and (Assn.eqTop (.var .z))) φ).at δ x).Nonempty →
      supp (𝔸 := N) δ ⊆ supp ((model N).substEnv (Subst.ofRen (Ren.wk (Γ := Γ))) δ) := by
  rintro ⟨γ, a⟩ x ⟨w, hw, _⟩
  rw [Model.substEnv_ofRen, Model.renEnv_wk, supp_prod]
  exact Finset.union_subset (Finset.Subset.refl _) (vis γ a ⟨w, hw⟩)

theorem visible (e : Proven (.eqLab L (.lam r) (.lam t) (.arr A P φ))) (he : Q.Entails P)
    (vis : ∀ γ a, (Q.sat (γ, a)).Nonempty → supp (𝔸 := N) a ⊆ supp γ) :
    Proven (.eqReg L.wk r t Q) := by
  have h := AddressTest.point_eqLab e (entry he) (retains vis)
  simp only [LTyR.substS_ofRen, ← LTyR.wk_eq_ren, subst_ofRen, RTm.ren] at h
  have q := specialize h (.var .z)
  rw [identity, identity] at q
  exact .conseqEq q (fun _ _ a => ⟨a, rfl⟩)

theorem visible_type (d : Proven (.lab m L (.lam r) (.arr A P φ))) (he : Q.Entails P)
    (vis : ∀ γ a, (Q.sat (γ, a)).Nonempty → supp (𝔸 := N) a ⊆ supp γ) :
    Proven (.reg m L.wk r Q φ) := by
  have h := AddressTest.point_lab d (entry he) (retains vis)
  simp only [LTyR.substS_ofRen, ← LTyR.wk_eq_ren, subst_ofRen, RTm.ren] at h
  have q := RootBeta.apply_lam h (.var .z)
  rw [identity] at q
  exact .conseq q (fun _ _ a => ⟨a, rfl⟩)

end SSA.BasePreservation.Abstraction.Proofs
