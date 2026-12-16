module

public import Silmaril.SSA.Krishnaswami9BA.Sig.EEqv.Thms
import Silmaril.Proofs.SSA.Krishnaswami599.Sig.SSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/SSubst.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

/-!
# The equality of erased terms and the substitution for the stoup
(notes/concurrent/equations.md 4.15; plan decision 53)

The rule `ax` of `EEqv` is under a substitution of values.  So the equality is closed under the
substitution for the stoup when the axioms are, and not for every family of axioms.

* `EEqv.ssubst_left`: **if each axiom, under a substitution of values and then a substitution for
  the stoup, is an equation, then `u = u'` gives `u[θ/k] = u'[θ/k]`.**
* `EEqv.ssubst_right`: `t = t'` gives `u[t/k] = u[t'/k]`, for every family of axioms.
* `EEqv.ssubst`: the two together.  `EEqv.ssubst_of_closed`: for a family of axioms that is closed
  under the two substitutions.
* `ETm.choice_ssubst`, `FlipAx.ssubst`: **the four laws of `flip` are closed under the substitution
  for the stoup.**  `FlipAx.eqv_ssubst`: so the equality with the laws of `flip` is.
  `ESig.ofFlip_ssubst`: the same, for the erased signature whose axioms are these laws.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace EEqv

variable {tid lck : S.Base}
  {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg → Prop}
  {Γ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

open ETm in
/-- **The equality is closed under the substitution for the stoup, in the term substituted into,
when the axioms are**: if `u = u'` then `u[θ/k] = u'[θ/k]`. -/
theorem ssubst_left
    (hA : ∀ {Γ₀ Γ : Ctx S} {L L₀ : S.LTy} {e e' : ETm S tid lck Γ₀ L .reg} (σ : Subst Γ₀ Γ)
      (θ : ETm S tid lck Γ L₀ (.lab L)), Ax e e' →
      EEqv Ax ((e.subst σ).ssubst θ) ((e'.subst σ).ssubst θ))
    {u u' : ETm S tid lck Γ L P} (h : EEqv Ax u u') (θ : ETm S tid lck Γ L₀ (.lab L)) :
    EEqv Ax (u.ssubst θ) (u'.ssubst θ) :=
  proof_ssubst_left hA h θ

/-- If `t = t'` then `u[t/k] = u[t'/k]`, for every family of axioms. -/
theorem ssubst_right (u : ETm S tid lck Γ L P) {t t' : ETm S tid lck Γ L₀ (.lab L)}
    (h : EEqv Ax t t') : EEqv Ax (u.ssubst t) (u.ssubst t') :=
  (EEqv.slet_beta t u).symm.trans ((EEqv.slet_congr h (.refl u)).trans (EEqv.slet_beta t' u))

/-- The equality is closed under the substitution for the stoup in both arguments, when the
axioms are. -/
theorem ssubst
    (hA : ∀ {Γ₀ Γ : Ctx S} {L L₀ : S.LTy} {e e' : ETm S tid lck Γ₀ L .reg} (σ : Subst Γ₀ Γ)
      (θ : ETm S tid lck Γ L₀ (.lab L)), Ax e e' →
      EEqv Ax ((e.subst σ).ssubst θ) ((e'.subst σ).ssubst θ))
    {u u' : ETm S tid lck Γ L P} {t t' : ETm S tid lck Γ L₀ (.lab L)} (hu : EEqv Ax u u')
    (ht : EEqv Ax t t') : EEqv Ax (u.ssubst t) (u'.ssubst t') :=
  (hu.ssubst_left hA t).trans (ssubst_right u' ht)

/-- The same, for a family of axioms that is closed under the substitution of values and under
the substitution for the stoup. -/
theorem ssubst_of_closed
    (hs : ∀ {Γ₀ Γ : Ctx S} {L : S.LTy} {e e' : ETm S tid lck Γ₀ L .reg} (σ : Subst Γ₀ Γ),
      Ax e e' → Ax (e.subst σ) (e'.subst σ))
    (hk : ∀ {Γ : Ctx S} {L L₀ : S.LTy} {e e' : ETm S tid lck Γ L .reg}
      (θ : ETm S tid lck Γ L₀ (.lab L)), Ax e e' → Ax (e.ssubst θ) (e'.ssubst θ))
    {u u' : ETm S tid lck Γ L P} {t t' : ETm S tid lck Γ L₀ (.lab L)} (hu : EEqv Ax u u')
    (ht : EEqv Ax t t') : EEqv Ax (u.ssubst t) (u'.ssubst t') :=
  ssubst (fun σ θ hax => .of_ax (hk θ (hs σ hax))) hu ht

end EEqv

/-! ## The laws of `flip` -/

namespace ETm

variable {tid lck : S.Base} {Γ : Ctx S} {L L₀ : S.LTy}

/-- The substitution for the stoup goes into the two sides of a choice. -/
theorem choice_ssubst (F : S.Flip) (e e' : ETm S tid lck Γ L .reg)
    (θ : ETm S tid lck Γ L₀ (.lab L)) :
    (choice F e e').ssubst θ = choice F (e.ssubst θ) (e'.ssubst θ) :=
  proof_choice_ssubst F e e' θ

end ETm

namespace FlipAx

variable {F : S.Flip} {tid lck : S.Base} {Γ : Ctx S} {L L₀ : S.LTy}

open ETm in
/-- **The four laws of `flip` are closed under the substitution for the stoup.** -/
theorem ssubst {e e' : ETm S tid lck Γ L .reg} (h : FlipAx F tid lck e e')
    (θ : ETm S tid lck Γ L₀ (.lab L)) : FlipAx F tid lck (e.ssubst θ) (e'.ssubst θ) :=
  proof_ssubst h θ

/-- The equality of erased terms with the laws of `flip` is closed under the substitution for
the stoup. -/
theorem eqv_ssubst {P : S.CTy} {u u' : ETm S tid lck Γ L P} {t t' : ETm S tid lck Γ L₀ (.lab L)}
    (hu : EEqv (FlipAx F tid lck) u u') (ht : EEqv (FlipAx F tid lck) t t') :
    EEqv (FlipAx F tid lck) (u.ssubst t) (u'.ssubst t') :=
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

end SSA
