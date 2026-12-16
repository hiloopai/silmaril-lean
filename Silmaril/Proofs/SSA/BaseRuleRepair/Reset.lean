module

public import Silmaril.SSA.BaseRuleRepair.Reset.Defs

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

/-- Substitution of effects implies both unit identities. -/
theorem unit_grades (g : EffectSubst E) : UnitGrades E := by
  constructor <;> intro Δ <;> simp only [← g.of_wk, g.seq, g.exhale, g.inhale]

private theorem sub (hq : Q'.Entails Q) : SubD (inv P Q) (inv P Q') := by
  refine .arr ?_ (Fx.le_refl _)
  rintro γ _ ⟨x, y, hx, hy, j⟩
  exact ⟨x, y, hx, hq γ hy, j⟩

private theorem precise_sub (hq : Silmaril.SSA.FixIgnores.Precise Q) (e : Q'.Entails Q) :
    Silmaril.SSA.FixIgnores.Precise Q' :=
  fun γ _ _ _ _ _ _ _ h k a b => hq γ h k (e γ a) (e γ b)

-- Only the canonical jumps and havocs are retyped under arbitrary
-- substitutions. This property is never required of the client.
private def Uniform (Sg : Specs I) (E : EffAlg I) (L : LTyR I Γ l)
    (r : RTm I Γ l .reg) (U : Assn I Γ) (a : (Δ : Ctx S) → E.E Δ) : Prop :=
  ∀ ⦃Δ⦄ (σ : Subst Γ Δ), Der Sg E (.reg .tot (L.substS σ) (r.subst σ) (U.substS σ) (a Δ))

private theorem here {a : (Δ : Ctx S) → E.E Δ} {r : RTm I Γ l .reg} {U : Assn I Γ}
    (d : Uniform Sg E L r U a) : Der Sg E (.reg .tot L r U (a Γ)) := by
  simpa only [LTyR.substS_id, RuleCorrespondence.subst_identity, Assn.substS_id] using d (Subst.id Γ)

private theorem restrict_domain {a : (Δ : Ctx S) → E.E Δ} {r : RTm I Γ l .reg} {U V : Assn I Γ}
    (d : Uniform Sg E L r U a) (e : V.Entails U) : Uniform Sg E L r V a :=
  fun _ σ => (d σ).conseq (fun γ => e (I.substEnv σ γ))

private theorem swap {U V : Assn I Γ} : (U.star V).Entails (V.star U) :=
  fun _ _ ⟨p, q, hp, hq, j⟩ => ⟨q, p, hq, hp, SepAlg.join_comm j⟩

private theorem refill {a : (Δ : Ctx S) → E.E Δ} {r : RTm I Γ l .reg} {U V : Assn I Γ}
    (law : ∀ {Δ}, E.wk (A := .unit) (E.wk (A := .unit) (a Δ)) = a (.unit :: .unit :: Δ))
    (hv : Silmaril.SSA.FixIgnores.Precise V) (d : Uniform Sg E L r (U.star V) a) :
    Uniform Sg E L (RTm.havoc V r) (U.star V) (fun Δ => E.seq E.exhale (E.seq E.inhale (a Δ))) := by
  intro Δ σ
  rw [subst_havoc, Assn.substS_star]
  let τ := (σ.comp (Subst.ofRen (Ren.wk (A := .unit)))).comp (Subst.ofRen (Ren.wk (A := .unit)))
  have f := restrict_domain d swap τ
  simp only [τ, ← subst_type_comp, ← subst_subst, ← Assn.substS_substS, LTyR.substS_ofRen,
    ← LTyR.wk_eq_ren, ← wk_eq_subst, Assn.substS_star, Assn.substS_ofRen, ← Assn.wk_eq_ren] at f
  let X := V.substS σ
  have k : Silmaril.SSA.FixIgnores.Precise X := fun γ => hv (I.substEnv σ γ)
  have room : Assn.Room (X.wk (A := .unit)) (X.wk.wk (A := .unit)) :=
    fun _ p hp _ w j => ⟨.unit, p, hp, w, j⟩
  rw [← law] at f
  exact (Der.refillTotal (F := U.substS σ) .unit k room (f.conseq (fun _ _ h => h.1))).conseq swap

private theorem call (t : RTm I Γ (.arr A) (.lab (.arr A)))
    (d : ∀ {Δ} (σ : Subst Γ Δ),
      Der Sg E (.lab .tot ((inv P Q).substS σ) (t.subst σ) ((inv P Q).substS σ))) :
    Uniform Sg E (inv P Q).wk (.app t.wk (.var .z)) (P.star Q) (fun _ => E.inhale) := by
  intro Δ τ
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := A))
  have h := d (σ.comp τ)
  simp only [← subst_type_comp, ← subst_subst, σ, LTyR.substS_ofRen, ← LTyR.wk_eq_ren,
    ← wk_eq_subst] at h
  let X := (P.star Q).map (fun γ : I.env (A :: A :: Γ) => (γ.1.1, γ.2)) (fun _ _ => rfl)
  change Der Sg E (.lab .tot _ _ ((LTyR.arr A X Fx.none).substS τ)) at h
  rw [LTyR.substS_arr] at h
  refine .conseq (.app h ((Tm.var .z).subst τ) ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩) ?_
  rw [← Assn.substS_subst]
  have e : (P.star Q).Entails (X.subst (.var .z)) := by
    rintro ⟨γ, a⟩ w hw
    change w ∈ (P.star Q).sat (γ, I.val (.var .z) (γ, a))
    rwa [Model.val_var]
  exact fun γ => e (I.substEnv τ γ)

private theorem label {r : RTm I (A :: Γ) l .reg} {U : Assn I (A :: Γ)} {a : (Δ : Ctx S) → E.E Δ}
    (d : Uniform Sg E L.wk r U a) {Δ} (σ : Subst Γ Δ) :
    Der Sg E (.lab .tot (L.substS σ) ((RTm.lam r).subst σ) ((LTyR.arr A U Fx.none).substS σ)) := by
  have f := d σ.lift
  rw [LTyR.substS_wk] at f
  rw [LTyR.substS_arr]
  exact (Der.lam f).subLab (.set_none _)

private theorem argument (r : RTm I (A :: Γ) l .reg) :
    (r.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = r := by
  rw [RTm.subst₁, ← subst_ofRen, subst_subst, ← Subst.lift_ofRen, Subst.lift_comp_cons, Subst.comp_id]
  have h : (Subst.ofRen (Ren.wk (Γ := Γ) (A := A))).cons (.var .z) = Subst.id (A :: Γ) := by
    funext B x
    cases x <;> rfl
  rw [h, RuleCorrespondence.subst_identity]

private theorem body (g : UnitGrades E) (hq : Silmaril.SSA.FixIgnores.Precise Q) :
    Uniform Sg E (inv P Q).wk (RTm.havoc Q (.app .stoup (.var .z))) (P.star Q)
      (fun _ => E.seq E.exhale (E.seq E.inhale E.inhale)) :=
  refill (a := fun _ => E.inhale) g.inhale hq (call .stoup (fun _ => .stoup))

private theorem entry_type (g : UnitGrades E) (hq : Silmaril.SSA.FixIgnores.Precise Q) :
    Der Sg E (.lab .part (inv P Q) (entry Q) (inv P Q)) :=
  ((Der.lam (here (body g hq))).subLab (.set_none _)).forgetLab

-- Rebuild argument β under the two unit binders of the restricted
-- havoc. Neither an equation nor a derivation needs a weakening law.
private theorem inside (g : UnitGrades E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (e : Q'.Entails Q) :
    Der Sg E (.eqReg (inv P Q).wk
      (RTm.havoc Q' (.app (entry Q).wk (.var .z)))
      (RTm.havoc Q' (RTm.havoc Q (.app .stoup (.var .z)))) (P.star Q')) := by
  have a := body (Sg := Sg) (P := P) g hq
  have j := call (entry Q) (fun σ => label a σ)
  let r : RTm I (A :: Γ) (.arr A) .reg := RTm.havoc Q (.app .stoup (.var .z))
  let σ := (Subst.ofRen (Ren.wk (Γ := A :: Γ) (A := .unit))).comp (Subst.ofRen (Ren.wk (A := .unit)))
  have eq : Der Sg E (.eqReg ((inv P Q).wk.substS σ)
      ((RTm.app (entry Q).wk (.var .z)).subst σ) (r.subst σ) ((P.star Q).substS σ)) := by
    have x := (j σ).forgetReg
    have y := (a σ).forgetReg
    have eval : ((r.ren (Ren.wk (A := A)).lift).subst σ.lift).subst₁ ((Tm.var .z).subst σ) = r.subst σ := by
      rw [← subst_subst₁, argument]
    change Der Sg E (.reg .part _ (r.subst σ) _ _) at y
    rw [← eval] at y
    have b := Der.arrBeta (r := (r.ren Ren.wk.lift).subst σ.lift) x y
    rwa [eval] at b
  have ent : (Q'.star P).Entails (P.star Q) := by
    rintro γ _ ⟨x, y, hx, hy, j⟩
    exact ⟨y, x, hy, e γ hx, SepAlg.join_comm j⟩
  have h := eq.conseqEq (P' := (Q'.star P).substS σ) (fun γ => ent (I.substEnv σ γ))
  simp only [σ, ← subst_type_comp, ← subst_subst, ← Assn.substS_substS, LTyR.substS_ofRen,
    ← LTyR.wk_eq_ren, ← wk_eq_subst, Assn.substS_ofRen, ← Assn.wk_eq_ren] at h
  have v := Der.congInhale (P := Q'.wk.wk) (F := P.wk) h
  exact (Der.congExhale (F := P) .unit (precise_sub hq e)
    (v.conseqEq (fun _ _ h => h.1))).conseqEq swap

/-- Reset absorption using only weakening of two constant effects across
the two unit witnesses. -/
theorem absorb_entry_units (g : UnitGrades E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (e : Q'.Entails Q) :
    Der Sg E (.eqLab (inv P Q) (.slet (entry Q) (entry Q')) (entry Q) (inv P Q')) := by
  have hq' := precise_sub hq e
  have s := sub (P := P) e
  have ent : (P.star Q').Entails (P.star Q) := by cases s; assumption
  have a := entry_type (Sg := Sg) (P := P) g hq
  have b := entry_type (Sg := Sg) (P := P) g hq'
  have r := body (Sg := Sg) (P := P) g hq
  have j := call (entry Q) (fun σ => label r σ)
  have outer := here (refill g.inhale hq' (restrict_domain j ent))
  have both := ((Der.lam outer).subLab (.set_none _)).forgetLab
  have cut := Der.stoupBetaLab (.sletLab (a.subLab s) b) both
  have small := restrict_domain r ent
  have absorb := Der.havocAbsorb e hq (here (refill g.refill hq' small)).forgetReg (here small).forgetReg
  exact cut.transLab (.congLam ((inside g hq e).transReg absorb))

/-- §4.9 with exactly the three distinct §4.1 endpoint typings.
No typing of the client or its reset in a larger context is assumed. -/
theorem ignores_weaken_units (g : UnitGrades E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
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
  have ab := Der.congSletLab ht.reflLab (absorb_entry_units g hq e)
  have cross := (Der.congSletLab (eq.subEq s) b.reflLab).transLab (assoc.symmLab.transLab ab)
  exact (eq.subEq s).transLab ((big.subEq s).symmLab.transLab (cross.symmLab.transLab little))

/-- The larger reset absorbs the more restricted reset placed before it.
Both stoup and entry assertions may depend on the argument. -/
theorem absorb_entry (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (e : Q'.Entails Q) :
    Der Sg E (.eqLab (inv P Q) (.slet (entry Q) (entry Q')) (entry Q) (inv P Q')) := by
  exact absorb_entry_units (unit_grades g) hq e

/-- §4.9 with exactly the three distinct §4.1 endpoint typings.
No typing of the client or its reset in a larger context is assumed. -/
theorem ignores_weaken (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (e : Q'.Entails Q) (ht : Der Sg E (.lab .part L t (inv P Q)))
    (hvq : Der Sg E (.lab .part L (hv Q t) (inv P Q)))
    (hvq' : Der Sg E (.lab .part L (hv Q' t) (inv P Q')))
    (eq : Der Sg E (.eqLab L t (hv Q t) (inv P Q))) :
    Der Sg E (.eqLab L t (hv Q' t) (inv P Q')) := by
  exact ignores_weaken_units (unit_grades g) hq e ht hvq hvq' eq

end SSA.BaseRuleRepair.Proofs
