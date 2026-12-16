module

public import Silmaril.SSA.Krishnaswami599.Sig.SSubst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.EEqv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Sig.SSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/SSubst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated


variable {S : Sig}

namespace EEqv

variable {𝒩 : S.ThrDes}
  {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop}
  {Γ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

open _root_.SSA.Designated.ETm in
/-- **The equality is closed under the substitution for the stoup, in the term substituted into,
when the axioms are**: if `u = u'` then `u[θ/k] = u'[θ/k]`. -/
theorem ssubst_left
    (hA : ∀ {Γ₀ Γ : Ctx S} {L L₀ : S.LTy} {e e' : ETm 𝒩 Γ₀ L .reg} (σ : Subst Γ₀ Γ)
      (θ : ETm 𝒩 Γ L₀ (.lab L)), Ax e e' →
      EEqv Ax ((e.subst σ).ssubst θ) ((e'.subst σ).ssubst θ))
    {u u' : ETm 𝒩 Γ L P} (h : EEqv Ax u u') (θ : ETm 𝒩 Γ L₀ (.lab L)) :
    EEqv Ax (u.ssubst θ) (u'.ssubst θ) :=
  proof_ssubst_left hA h θ

/-- If `t = t'` then `u[t/k] = u[t'/k]`, for every family of axioms. -/
theorem ssubst_right (u : ETm 𝒩 Γ L P) {t t' : ETm 𝒩 Γ L₀ (.lab L)}
    (h : EEqv Ax t t') : EEqv Ax (u.ssubst t) (u.ssubst t') :=
  (EEqv.slet_beta t u).symm.trans ((EEqv.slet_congr h (.refl u)).trans (EEqv.slet_beta t' u))

/-- The equality is closed under the substitution for the stoup in both arguments, when the
axioms are. -/
theorem ssubst
    (hA : ∀ {Γ₀ Γ : Ctx S} {L L₀ : S.LTy} {e e' : ETm 𝒩 Γ₀ L .reg} (σ : Subst Γ₀ Γ)
      (θ : ETm 𝒩 Γ L₀ (.lab L)), Ax e e' →
      EEqv Ax ((e.subst σ).ssubst θ) ((e'.subst σ).ssubst θ))
    {u u' : ETm 𝒩 Γ L P} {t t' : ETm 𝒩 Γ L₀ (.lab L)} (hu : EEqv Ax u u')
    (ht : EEqv Ax t t') : EEqv Ax (u.ssubst t) (u'.ssubst t') :=
  (hu.ssubst_left hA t).trans (ssubst_right u' ht)

/-- The same, for a family of axioms that is closed under the substitution of values and under
the substitution for the stoup. -/
theorem ssubst_of_closed
    (hs : ∀ {Γ₀ Γ : Ctx S} {L : S.LTy} {e e' : ETm 𝒩 Γ₀ L .reg} (σ : Subst Γ₀ Γ),
      Ax e e' → Ax (e.subst σ) (e'.subst σ))
    (hk : ∀ {Γ : Ctx S} {L L₀ : S.LTy} {e e' : ETm 𝒩 Γ L .reg}
      (θ : ETm 𝒩 Γ L₀ (.lab L)), Ax e e' → Ax (e.ssubst θ) (e'.ssubst θ))
    {u u' : ETm 𝒩 Γ L P} {t t' : ETm 𝒩 Γ L₀ (.lab L)} (hu : EEqv Ax u u')
    (ht : EEqv Ax t t') : EEqv Ax (u.ssubst t) (u'.ssubst t') :=
  ssubst (fun σ θ hax => .of_ax (hk θ (hs σ hax))) hu ht

end EEqv

/-! ## The laws of `flip` -/

namespace ETm

variable {𝒩 : S.ThrDes} {Γ : Ctx S} {L L₀ : S.LTy}

/-- The substitution for the stoup goes into the two sides of a choice. -/
theorem choice_ssubst (F : S.Flip) (e e' : ETm 𝒩 Γ L .reg)
    (θ : ETm 𝒩 Γ L₀ (.lab L)) :
    (choice F e e').ssubst θ = choice F (e.ssubst θ) (e'.ssubst θ) :=
  proof_choice_ssubst F e e' θ

end ETm

namespace FlipAx

variable {F : S.Flip} {𝒩 : S.ThrDes} {Γ : Ctx S} {L L₀ : S.LTy}

open _root_.SSA.Designated.ETm in
/-- **The four laws of `flip` are closed under the substitution for the stoup.** -/
theorem ssubst {e e' : ETm 𝒩 Γ L .reg} (h : FlipAx F 𝒩 e e')
    (θ : ETm 𝒩 Γ L₀ (.lab L)) : FlipAx F 𝒩 (e.ssubst θ) (e'.ssubst θ) :=
  proof_ssubst h θ

/-- The equality of erased terms with the laws of `flip` is closed under the substitution for
the stoup. -/
theorem eqv_ssubst {P : S.CTy} {u u' : ETm 𝒩 Γ L P} {t t' : ETm 𝒩 Γ L₀ (.lab L)}
    (hu : EEqv (FlipAx F 𝒩) u u') (ht : EEqv (FlipAx F 𝒩) t t') :
    EEqv (FlipAx F 𝒩) (u.ssubst t) (u'.ssubst t') :=
  EEqv.ssubst_of_closed (fun σ h => h.subst σ) (fun θ h => h.ssubst θ) hu ht

end FlipAx

/-- The equality of the erased signature whose axioms are the laws of `flip` is closed under the
substitution for the stoup. -/
theorem ESig.ofFlip_ssubst (S : Sig) (flip : S.Flip) (loc tid lck : S.Base) {Γ : Ctx S}
    {L L₀ : S.LTy} {P : S.CTy} {u u' : (ESig.ofFlip S flip loc tid lck).Tm Γ L P}
    {t t' : (ESig.ofFlip S flip loc tid lck).Tm Γ L₀ (.lab L)}
    (hu : (ESig.ofFlip S flip loc tid lck).Eqv u u')
    (ht : (ESig.ofFlip S flip loc tid lck).Eqv t t') :
    (ESig.ofFlip S flip loc tid lck).Eqv (u.ssubst t) (u'.ssubst t') :=
  FlipAx.eqv_ssubst hu ht

end SSA.Designated
