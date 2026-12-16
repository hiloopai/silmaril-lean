module

public import Silmaril.SSA.RuleCorrespondence.Reset

/-!
# Weakening a reset without weakening the client

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.1, 4.9 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair.Proofs

open Ref Nom BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR I Γ l}

variable {A : S.Ty} {P Q Q' : Assn I (A :: Γ)} {t : RTm I Γ l (.lab (.arr A))}

private theorem sub (hq : Q'.Entails Q) : SubD (inv P Q) (inv P Q') := by
  refine .arr ?_ (Fx.le_refl _)
  rintro γ _ ⟨x, y, hx, hy, j⟩
  exact ⟨x, y, hx, hq γ hy, j⟩

private theorem precise_sub (hq : Silmaril.SSA.FixIgnores.Precise Q) (e : Q'.Entails Q) :
    Silmaril.SSA.FixIgnores.Precise Q' :=
  fun γ _ _ _ _ _ _ _ h k a b => hq γ h k (e γ a) (e γ b)

private theorem entry_type (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q) :
    Der Sg E (.lab .part (inv P Q) (entry Q) (inv P Q)) :=
  ResourceLaws.hv_typed g hq .stoup

-- Only the canonical reset crosses this binder. Rebuild it in the new
-- context; the type and reset have exactly the renamed assertions.
private theorem entry_wk (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q) :
    Der Sg E (.lab .part ((inv P Q).wk (A := A)) (entry Q).wk (inv P Q).wk) := by
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := A))
  have k : Silmaril.SSA.FixIgnores.Precise (Q.substS σ.lift) := fun γ => hq (I.substEnv σ.lift γ)
  have d := entry_type (Sg := Sg) (P := P.substS σ.lift) g k
  rw [LTyR.wk_eq_ren, ← LTyR.substS_ofRen, wk_eq_subst]
  simpa only [entry, hv, inv, LTyR.substS_arr, Assn.substS_star, RTm.subst,
    subst_havoc, RTm.wk, RTm.ren, Tm.subst, Tm.up_pure, Subst.lift, σ] using d

-- The pointwise β and absorption argument is adapted from
-- RuleCorrespondence.Reset. It runs only on the bare stoup.
private theorem argument (r : RTm I (A :: Γ) l .reg) :
    (r.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = r := by
  rw [RTm.subst₁, ← subst_ofRen, subst_subst, ← Subst.lift_ofRen, Subst.lift_comp_cons, Subst.comp_id]
  have h : (Subst.ofRen (Ren.wk (Γ := Γ) (A := A))).cons (.var .z) = Subst.id (A :: Γ) := by
    funext B x
    cases x <;> rfl
  rw [h, RuleCorrespondence.subst_identity]

private theorem jump (d : Der Sg E (.lab .part (L.wk (A := A)) t.wk (inv P Q).wk)) :
    Der Sg E (.reg .part L.wk (.app t.wk (.var .z)) (P.star Q) E.inhale) := by
  refine .conseq (.app d (.var .z) ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩) ?_
  rintro ⟨γ, x⟩ w h
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using h

/-- The larger reset absorbs the more restricted reset placed before it.
Both stoup and entry assertions may depend on the argument. -/
theorem absorb_entry (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (e : Q'.Entails Q) :
    Der Sg E (.eqLab (inv P Q) (.slet (entry Q) (entry Q')) (entry Q) (inv P Q')) := by
  have hq' := precise_sub hq e
  have s := sub (P := P) e
  have ent : (P.star Q').Entails (P.star Q) := by cases s; assumption
  have a := entry_type (Sg := Sg) (P := P) g hq
  have b := entry_type (Sg := Sg) (P := P) g hq'
  have z := entry_wk (Sg := Sg) (P := P) g hq
  let r : RTm I (A :: Γ) (.arr A) .reg := RTm.havoc Q (.app .stoup (.var .z))
  have d := ResourceLaws.havoc_typed g hq (jump (Sg := Sg) (t := .stoup) (L := inv P Q) .stoup)
  change Der Sg E (.reg .part _ r _ _) at d
  have β : Der Sg E (.eqReg (inv P Q).wk (.app (entry Q).wk (.var .z)) r (P.star Q)) := by
    rw [← argument r] at d
    have f := Der.arrBeta (r := r.ren Ren.wk.lift) (jump z) d
    rw [argument] at f
    exact f
  have small := d.conseq ent
  have absorb := Der.havocAbsorb e hq (ResourceLaws.havoc_typed g hq' small) small
  have cut := Der.stoupBetaLab (.sletLab (a.subLab s) b) (ResourceLaws.hv_typed g hq' (z.subLab s.wk))
  exact cut.transLab (.congLam ((ResourceLaws.havoc_cong g hq' (β.conseqEq ent)).transReg absorb))

/-- §4.9 with exactly the three distinct §4.1 endpoint typings.
No typing of the client or its reset in a larger context is assumed. -/
theorem ignores_weaken (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (e : Q'.Entails Q) (ht : Der Sg E (.lab .part L t (inv P Q)))
    (hvq : Der Sg E (.lab .part L (hv Q t) (inv P Q)))
    (hvq' : Der Sg E (.lab .part L (hv Q' t) (inv P Q')))
    (eq : Der Sg E (.eqLab L t (hv Q t) (inv P Q))) :
    Der Sg E (.eqLab L t (hv Q' t) (inv P Q')) := by
  have s := sub (P := P) e
  have a := entry_type (Sg := Sg) (P := P) g hq
  have b := entry_type (Sg := Sg) (P := P) g (precise_sub hq e)
  have big := Der.stoupBetaLab (.sletLab ht a) hvq
  have little := Der.stoupBetaLab (.sletLab (ht.subLab s) b) hvq'
  have assoc := Der.stoupBetaLab (.sletLab ht (.sletLab (a.subLab s) b)) (.sletLab (hvq.subLab s) b)
  have ab := Der.congSletLab ht.reflLab (absorb_entry g hq e)
  have cross := (Der.congSletLab (eq.subEq s) b.reflLab).transLab (assoc.symmLab.transLab ab)
  exact (eq.subEq s).transLab ((big.subEq s).symmLab.transLab (cross.symmLab.transLab little))

end SSA.BaseRuleRepair.Proofs
