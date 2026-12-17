module

public import Silmaril.SSA.BasePreservation.ObservedBlock.Defs
import Silmaril.SSA.RuleCorrespondence.Control

/-! Recover the body on actual observation inputs. The observed
argument adds no names there, so substitution needs no general S2.
The converse construction uses read-only invariance over the jump. -/

public section
namespace SSA.BasePreservation.ObservedBlock.Proofs
open Ref Nom SSA.Std BaseStructure Standard Footprints Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
  {L : LTyR (model N) Γ l} {m : Mode} {ε : Fx}
  {R : Assn (model N) Γ} {H : Assn (model N) (A :: Γ)} {u : RTm (model N) (A :: Γ) l .reg}

local notation "E" => HeapTypicality.effects N

private theorem use_top (u : RTm (model N) (A :: Γ) l .reg) :
    (u.subst (Subst.ofRen (Ren.wk (A := A))).lift).subst₁ (.var .z) = u := by
  rw [RTm.subst₁, subst_subst, Subst.lift_comp_cons, Subst.comp_id]
  have h : (Subst.ofRen Ren.wk).cons (.var .z) = Subst.id (A :: Γ) := by
    funext X x
    cases x <;> rfl
  rw [h, RuleCorrespondence.subst_identity]

private theorem functional (h : ∀ γ, (H.fam γ).Functional) (σ : Subst Γ Δ) :
    ∀ δ, ((H.substS σ.lift).fam δ).Functional := by
  intro δ
  rw [RTm.fam_substS]
  exact h _

private def Needs : Site.J N → Prop
  | .reg (Γ := Γ) _ _ r P _ => ∀ A (H : Assn (model N) (A :: Γ)) u, r = .observe A H u →
      ∀ γ w, w ∈ P.sat γ → ∀ δ, (H.fam δ).Functional
  | _ => True

private theorem needs {j : Site.J N} (d : Proven j) : Needs j := by
  induction d with
  | observe _ hf _ _ =>
    intro _ _ _ e _ _ _
    cases e
    exact hf
  | eqEffectReg _ _ _ ih _ _ | forgetReg _ ih | subEffectReg _ _ ih | narrowReg _ _ ih
  | thenReg _ _ ih => exact ih
  | conseq _ hp ih => exact fun _ _ _ h γ w hw => ih _ _ _ h γ w (hp γ hw)
  | or _ _ ih k => exact fun _ _ _ h γ w hw => hw.elim (ih _ _ _ h γ w) (k _ _ _ h γ w)
  | exReg _ ih =>
    rintro A H u rfl γ w ⟨x, hx⟩ δ
    have a := ih _ _ _ rfl (γ, x) w hx (δ, x)
    rwa [RTm.fam_ren, Model.renEnv_wk] at a
  | bot => exact fun _ _ _ _ _ _ h => h.elim
  | frameReg _ _ ih =>
    rintro _ _ _ h γ _ ⟨p, _, hp, _, _⟩
    exact ih _ _ _ h γ p hp
  | roInv _ _ _ _ _ ih =>
    rintro _ _ _ h γ _ ⟨p, _, ⟨hp, _⟩, _, _⟩
    exact ih _ _ _ h γ p hp
  | _ => first | exact trivial | intro _ _ _ h; cases h

theorem continuation (hr : Owned R)
    (d : Proven (.reg m L (.observe A H u) R ε)) :
    Proven (.reg m L.wk u (reached H R) ε) := by
  by_cases hf : ∀ γ, (H.fam γ).Functional
  swap
  · refine .subEffectReg (.conseq .bot ?_) (Fx.one_le _)
    exact fun δ w hw => hf (needs d _ _ _ rfl δ.1 w hw.2)
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := A))
  have k : Proven (.reg m (L.substS σ) ((RTm.observe A H u).subst σ) (reached H R) ε) := by
    refine AddressTest.point_reg d ?_ ?_
    · rintro ⟨γ, a⟩ w ⟨_, hw⟩
      change w ∈ R.sat ((model N).substEnv σ (γ, a))
      rwa [Model.substEnv_ofRen, Model.renEnv_wk]
    · rintro ⟨γ, a⟩ ⟨w, ⟨p, f, hp, _, j⟩, hw⟩
      rw [Model.substEnv_ofRen, Model.renEnv_wk, supp_prod]
      refine Finset.union_subset (Finset.Subset.refl _) ((hf γ).supp_witness hp |>.trans ?_)
      have bound := hr γ w hw
      rw [Heap.w1 _ _ _ j] at bound
      exact Finset.union_subset (H.supp_fam γ) (Finset.subset_union_left.trans bound)
  rw [RTm.subst] at k
  have hv : (reached H R).Entails (Coarse.enabled (H.substS σ.lift) (.var .z)) := by
    rintro ⟨γ, a⟩ w ⟨⟨p, f, hp, _, j⟩, _⟩
    refine ⟨p, f, ?_, trivial, j⟩
    change p ∈ H.sat ((model N).substEnv σ.lift ((γ, a), (model N).val (.var .z) (γ, a)))
    rwa [Model.substEnv_lift, Model.substEnv_ofRen, Model.renEnv_wk, Model.val_var]
  have h := (Coarse.contract (functional hf σ) hv k).1
  rwa [use_top, LTyR.substS_ofRen, ← LTyR.wk_eq_ren] at h

theorem relay (hf : ∀ γ, (H.fam γ).Functional) (h : R.Entails (H.star .top).ex) :
    Proven (.reg .tot (.arr A (reached H R) .one)
      (.observe A H (.app .stoup (.var .z))) R Fx.one) := by
  let K := LTyR.arr A (H.star .top) Fx.one
  let r : RTm (model N) Γ (.arr A) .reg := .observe A H (.app .stoup (.var .z))
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := A))
  let T := H.substS σ.lift
  let v : Tm sig .pure (A :: Γ) A := .var .z
  have key : T.subst v = H := by
    refine Assn.ext fun ⟨γ, a⟩ => ?_
    change H.sat ((model N).substEnv σ.lift ((γ, a), (model N).val (.var .z) (γ, a))) = H.sat (γ, a)
    rw [Model.substEnv_lift, Model.substEnv_ofRen, Model.renEnv_wk, Model.val_var]
    rfl
  have jump : Proven (.reg .tot (K.wk (A := A)).wk (.app .stoup (.var .z))
      ((((T.subst v).star .top).wk).and (Assn.eqTop v)) Fx.one) := by
    rw [key]
    refine .conseq (.app .stoup (.var .z) (Fx.le_refl _)) ?_
    rintro ⟨⟨γ, a⟩, b⟩ w ⟨hw, he⟩
    change b = (model N).val (.var .z) (γ, a) at he
    rw [Model.val_var] at he
    change b = a at he
    subst b
    change w ∈ (H.star .top).sat (γ, (model N).val (Γ := A :: A :: Γ) (.var .z) ((γ, a), a))
    rwa [Model.val_var]
  have obs := Der.observe (𝓔 := E) (ε := Fx.one) v (functional hf σ) jump
  have eq : r.subst σ = .observe A T (.app .stoup (.var .z)) := by
    simp only [r, RTm.subst, T, Tm.subst, Subst.lift, Tm.up_pure]
  rw [← eq] at obs
  change Proven (.reg .tot K.wk (r.subst σ) ((T.subst v).star .top) (Fx.one.both Fx.one)) at obs
  rw [key, ← wk_eq_subst] at obs
  have t := Der.exReg (𝓔 := E) (ε := Fx.one.both Fx.one) obs
  have inv := Der.roInv t ⟨trivial, trivial⟩ R .emp Fx.one
  rw [Std.star_emp, LTyR.star_emp] at inv
  refine .subEffectReg (.conseq (.narrowReg inv (.arr (fun _ _ k => k) (Fx.one_le _))) ?_) ?_
  · exact fun γ w hw => ⟨h γ hw, hw⟩
  · exact ⟨fun _ => ⟨⟨trivial, trivial⟩, trivial⟩, fun _ => ⟨⟨trivial, trivial⟩, trivial⟩,
      fun _ => ⟨⟨trivial, trivial⟩, trivial⟩⟩

theorem block (hr : Owned R)
    {b : RTm (model N) (A :: Γ) l .reg}
    (d : Proven (.reg m L (.observe A H (.app (RTm.lam b).wk (.var .z))) R ε)) :
    Proven (.lab m L (.lam b) (.arr A (reached H R) ε)) ∧
      Proven (.reg m (.arr A (reached H R) .one) (.observe A H (.app .stoup (.var .z))) R Fx.one) := by
  have g := continuation hr d
  simp only [wk_eq_subst, RTm.subst] at g
  have a := (RootBeta.ValueStep.contract (.arrow _ (.var .z)) g).1
  rw [use_top] at a
  refine ⟨.lam (𝓔 := E) a, ?_⟩
  by_cases hf : ∀ δ, (H.fam δ).Functional
  swap
  · exact .conseq .bot (fun γ w hw => hf (needs d _ _ _ rfl γ w hw))
  refine toMode_reg (relay hf ?_) (fun _ => rfl)
  intro γ w hw
  obtain ⟨x, p, f, hp, j⟩ := Coarse.has_part d hw
  exact ⟨x, p, f, hp, trivial, j⟩

end SSA.BasePreservation.ObservedBlock.Proofs
