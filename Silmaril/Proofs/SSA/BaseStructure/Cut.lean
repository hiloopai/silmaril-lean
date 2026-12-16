module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules
import Silmaril.Proofs.SSA.BaseStructure.Value
import Silmaril.Proofs.SSA.BaseStructure.Term
import Silmaril.Proofs.SSA.BaseStructure.Scope

/-!
# Substitution at the active stoup

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-- forget-↓, to a mode below. -/
theorem toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyR I Γ l} {r : RTm I Γ l .reg}
    {P : Assn I Γ} {ε : 𝓔.E Γ} (h : Der Sg 𝓔 (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    Der Sg 𝓔 (.reg μ' L r P ε) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetReg h

/-- forget-↓, to a mode below, for a label term. -/
theorem toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k} (h : Der Sg 𝓔 (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : Der Sg 𝓔 (.lab μ' L t M) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetLab h

/-- Weakening in the native syntax of the base rules. -/
theorem weaken (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq) (hn : ¬ R .replace)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) (A : S.Ty) : On Sg 𝓔 R (wk A j) := by
  have ih := on_wk g hq hq' hn h A
  cases j <;> simpa only [wk, subst, ctx, LTyR.substS_ofRen, ← LTyR.wk_eq_ren,
    Assn.substS_ofRen, ← Assn.wk_eq_ren, ← wk_eq_subst, g.of_wk] using ih

theorem mode_insert {μ μ' : Mode} {l k : S.LTy} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : On Sg 𝓔 NoReplace (.lab μ L t M)) (hμ : Mode.Below μ' μ) :
    On Sg 𝓔 NoReplace (.lab μ' L t M) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetLab (by unfold NoReplace; decide) h

theorem wk_insert (g : EffectSubst 𝓔) {μ : Mode} {l k : S.LTy} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k} {F : Assn I Γ}
    (ht : On Sg 𝓔 NoReplace (.lab μ L t (M.star F))) (A : S.Ty) :
    On Sg 𝓔 NoReplace (.lab μ (L.wk (A := A)) t.wk (M.wk.star F.wk)) := by
  have h := weaken g (R := NoReplace) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) (fun h => h rfl) ht A
  simpa only [wk, LTyR.wk_star] using h

theorem wk_inhale_seq (g : EffectSubst 𝓔) {A : S.Ty} (ε : 𝓔.E Γ) :
    𝓔.wk (A := A) (𝓔.seq 𝓔.inhale ε) = 𝓔.seq 𝓔.inhale (𝓔.wk ε) := by
  rw [← g.of_wk, g.seq, g.inhale, g.of_wk]

/-- S4 for both modes, with an arbitrary separating frame at the cut. -/
theorem stoupOK (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) {j : Judg I 𝓔}
    (h : Scoped Sg 𝓔 False j) : StoupOK Sg j := by
  induction h with
  | stoup => intro μ' l₀ L t F _ ht; exact toDer ht
  | fst _ ih => intro μ' l₀ L t F hμ ht; exact .fst (ih μ' l₀ L t F hμ ht)
  | snd _ ih => intro μ' l₀ L t F hμ ht; exact .snd (ih μ' l₀ L t F hμ ht)
  | pair _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .pair (ih μ' l₀ L t F hμ ht) (ih' μ' l₀ L t F hμ ht)
  | top => intro μ' l₀ L t F _ _; exact .top
  | lam _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .lam (ih μ' l₀ L.wk t.wk F.wk hμ (wk_insert g ht _))
  | fix _ hb ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact .fix (ih .part l₀ L t F hμ ht) (.frameLab hb F)
  | fixTotal ρ hρ hwf _ hb ih =>
    intro μ' l₀ L t F hμ ht
    have hb' := Der.frameLab hb F.wk
    simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at hb'
    cases μ' with
    | tot => exact .subLab (.fixTotal ρ hρ hwf (ih .tot l₀ L t F hμ ht) hb') (SubD.ex_star F _)
    | part =>
      exact .subLab (.fix (ih .part l₀ L t F hμ ht) (.exLab
        (.narrowLab (.forgetLab hb') (.prod (SubD.refl _) (SubD.ex_wk_lower ρ hρ _)))))
        (SubD.ex_star F _)
  | forgetLab _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact ih .part l₀ L t F (Mode.Below.part _) ht
  | sletLab _ hq ih =>
    intro μ' l₀ L t F hμ ht
    exact .sletLab (ih μ' l₀ L t F hμ ht) (.frameLab (toMode_lab hq hμ) F)
  | subLab _ hM ih =>
    intro μ' l₀ L t F hμ ht
    exact .subLab (ih μ' l₀ L t F hμ ht) (hM.star F)
  | narrowLab _ hL ih =>
    intro μ' l₀ L t F hμ ht
    exact ih μ' l₀ L t F hμ (.subLab (by unfold NoReplace; decide) ht (hL.star F))
  | meet _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .subLab (.meet (ih μ' l₀ L t F hμ ht) (ih' μ' l₀ L t F hμ ht))
      (SubD.meet_star F _ _)
  | frameLab _ F₀ ih =>
    intro μ' l₀ L t F hμ ht
    rw [LTyR.star_assoc] at ht ⊢
    exact ih μ' l₀ L t (F₀.star F) hμ ht
  | exLab _ ih =>
    intro μ' l₀ L t F hμ ht
    have h := ih μ' l₀ L.wk t.wk F.wk hμ (wk_insert g ht _)
    rw [← ssubst_wk] at h
    exact .subLab (.exLab h) (SubD.ex_star F _)
  | app _ v hφ ih =>
    intro μ' l₀ L t F hμ ht
    exact .app (ih μ' l₀ L t F hμ ht) v hφ
  | let_ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .let_ (.conseq (ih μ' l₀ L.wk t.wk F.wk hμ (wk_insert g ht _))
      (Assn.pure_wk (Assn.isPure_eqTop _)))
  | letpair _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .letpair (.conseq (ih μ' l₀ L.wk.wk t.wk.wk F.wk.wk hμ
      (wk_insert g (wk_insert g ht _) _)) (Assn.pure_wk₂ (Assn.isPure_pairTop _)))
  | case _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .case
      (.conseq (ih μ' l₀ L.wk t.wk F.wk hμ (wk_insert g ht _))
        (Assn.pure_wk (Assn.isPure_inlTop _)))
      (.conseq (ih' μ' l₀ L.wk t.wk F.wk hμ (wk_insert g ht _))
        (Assn.pure_wk (Assn.isPure_inrTop _)))
  | abort v => intro μ' l₀ L t F _ _; exact .abort v
  | sletReg _ hq ih =>
    intro μ' l₀ L t F hμ ht
    exact .sletReg (ih μ' l₀ L t F hμ ht) (.frameReg (toMode_reg hq hμ) F)
  | conseq _ hP ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (ih μ' l₀ L t F hμ ht) (Assn.star_mono_left hP F)
  | narrowReg _ hL ih =>
    intro μ' l₀ L t F hμ ht
    exact ih μ' l₀ L t F hμ (.subLab (by unfold NoReplace; decide) ht (hL.star F))
  | or _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (.or (ih μ' l₀ L t F hμ ht) (ih' μ' l₀ L t F hμ ht)) Assn.or_star
  | bot => intro μ' l₀ L t F _ _; exact .conseq (.bot) Assn.bot_star
  | frameReg _ F₀ ih =>
    intro μ' l₀ L t F hμ ht
    rw [LTyR.star_assoc] at ht
    exact .conseq (ih μ' l₀ L t (F₀.star F) hμ ht) Assn.star_assoc_mp
  | exReg _ ih =>
    intro μ' l₀ L t F hμ ht
    have h := ih μ' l₀ L.wk t.wk F.wk hμ (wk_insert g ht _)
    rw [← ssubst_wk] at h
    exact .conseq (.exReg h) Assn.ex_star_wk
  | forgetReg _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact ih .part l₀ L t F (Mode.Below.part _) ht
  | op v e _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (.op v e (.conseq (ih μ' l₀ L.wk t.wk F.wk hμ (wk_insert g ht _))
      Assn.star_assoc_wk)) Assn.star_assoc_mp
  | opFresh v e hf _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (.opFresh v e hf (.conseq (ih μ' l₀ L.wk t.wk F.wk hμ
      (wk_insert g ht _)) (Assn.pure_assoc_wk Assn.isPure_fresh))) Assn.star_assoc_mp
  | inhale _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact .inhale (.conseq (ih .part l₀ L.wk t.wk F.wk hμ (wk_insert g ht _))
      Assn.star_assoc_wk)
  | inhaleTotal hav _ ih =>
    intro μ' l₀ L t F hμ ht
    cases μ' with
    | tot =>
      exact .inhaleTotal hav (.conseq (ih .tot l₀ L.wk t.wk F.wk hμ (wk_insert g ht _))
        Assn.star_assoc_wk)
    | part =>
      exact .inhale (.conseq (ih .part l₀ L.wk t.wk F.wk hμ (wk_insert g ht _))
        Assn.star_assoc_wk)
  | exhale e hd _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (.exhale e hd (.conseq (ih μ' l₀ L.wk t.wk F.wk hμ
      (wk_insert g ht _)) (Assn.pure_wk (Assn.isPure_eqTop _)))) Assn.star_assoc_mp
  | observe e hf _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (.observe e hf (.conseq (ih μ' l₀ L.wk t.wk F.wk hμ
      (wk_insert g ht _)) (Assn.pure_assoc_wk' (Assn.isPure_eqTop _)))) Assn.star_assoc_mp
  | new _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .new (.conseq (ih μ' l₀ L.wk t.wk F.wk hμ (wk_insert g ht _))
      (Assn.pure_wk Assn.isPure_fresh))
  | subEffectReg _ hle ih =>
    intro μ' l₀ L t F hμ ht
    exact .subEffectReg (ih μ' l₀ L t F hμ ht) (f F hle)
  | thenReg hn => exact hn.elim
  | thenLab hn => exact hn.elim
  | eqEffectReg h₁ h₂ h₃ ih ih' =>
    intro μ' l₀ L t F hμ ht
    have htp := mode_insert ht (Mode.Below.part _)
    have e₁ := ih .part l₀ L t F (Mode.Below.part _) htp
    have e₂ := ih' .part l₀ L t F (Mode.Below.part _) htp
    have s₁ := Der.sletReg (toDer htp)
      (.frameReg (toMode_reg (scoped_der h₁) (Mode.Below.part _)) F)
    have s₂ := Der.sletReg (toDer htp) (.frameReg (scoped_der h₃) F)
    exact .eqEffectReg (ih μ' l₀ L t F hμ ht)
      (.transReg (.symmReg (.stoupBetaReg s₁ e₁))
        (.transReg (.congSletReg (.reflLab (toDer htp)) (.frameEq h₂ F)) (.stoupBetaReg s₂ e₂)))
      e₂
  | eqEffectLab h₁ hM h₂ h₃ ih ih' =>
    intro μ' l₀ L t F hμ ht
    have htp := mode_insert ht (Mode.Below.part _)
    have e₁ := ih .part l₀ L t F (Mode.Below.part _) htp
    have e₂ := ih' .part l₀ L t F (Mode.Below.part _) htp
    have s₁ := Der.sletLab (toDer htp)
      (.frameLab (toMode_lab (scoped_der h₁) (Mode.Below.part _)) F)
    have s₂ := Der.sletLab (toDer htp) (.frameLab (scoped_der h₃) F)
    have hM' := LTyR.star_set_eq hM F
    exact .eqEffectLab (ih μ' l₀ L t F hμ ht) hM'
      (.transLab (.effEqLab (.symmLab (.stoupBetaLab s₁ e₁)) rfl hM')
        (.transLab (.congSletLab (.reflLab (toDer htp)) (.frameEqLab h₂ F)) (.stoupBetaLab s₂ e₂)))
      e₂

  | par h₁ h₂ ht₁ ht₂ _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    have h := ih .part l₀ L.wk.wk t.wk.wk F.wk.wk hμ (wk_insert g (wk_insert g ht _) _)
    rw [Std.star_assoc] at h ⊢
    exact .par h₁ h₂ ht₁ ht₂ h
  | refillTotal e hd hr _ ih =>
    intro μ' l₀ L t F hμ ht
    have h := ih μ' l₀ L.wk.wk t.wk.wk F.wk.wk hμ (wk_insert g (wk_insert g ht _) _)
    rw [← Assn.and_pure_star_eq (fun _ _ _ hp => hp), Std.star_assoc] at h
    rw [Std.star_assoc]
    cases μ' with
    | tot => exact .refillTotal e hd hr h
    | part =>
      refine .exhale e hd ?_
      rw [wk_inhale_seq g]
      refine .inhale (.conseq h ?_)
      rintro γ _ ⟨p, q, hp, ⟨hq, he⟩, hj⟩
      exact ⟨⟨p, q, hp, hq, hj⟩, he⟩
  | newInhaleTotal ha _ ih =>
    intro μ' l₀ L t F hμ ht
    have h := ih μ' l₀ L.wk.wk t.wk.wk F.wk.wk hμ (wk_insert g (wk_insert g ht _) _)
    rw [← Assn.and_pure_star_eq (fun _ _ _ hp => hp), Std.star_assoc] at h
    cases μ' with
    | tot => exact .newInhaleTotal ha h
    | part =>
      refine .new ?_
      rw [wk_inhale_seq g]
      refine .inhale (.conseq h ?_)
      rintro γ _ ⟨p, q, hp, ⟨hq, he⟩, hj⟩
      exact ⟨⟨p, q, hp, hq, hj⟩, he⟩

variable {μ μ' : Mode} {l₀ l k : S.LTy} {L : LTyR I Γ l₀} {M : LTyR I Γ l}
  {t : RTm I Γ l₀ (.lab l)}

/-- S4 at the active stoup. The region keeps its effect, including the exits. -/
theorem ssubst_reg (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (hr : Scoped Sg 𝓔 True (.reg μ M r P ε)) (hm : Mode.Below μ' μ)
    (ht : On Sg 𝓔 NoReplace (.lab μ' L t M)) : Der Sg 𝓔 (.reg μ' L (r.ssubst t) P ε) := by
  have h := stoupOK g f (scopedThen a rep hr).1 μ' l₀ L t Assn.emp hm
    (by simpa only [LTyR.star_emp] using ht)
  rwa [Std.star_emp] at h

/-- S4 at a label, with the output type unchanged. -/
theorem ssubst_lab (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {s : RTm I Γ l (.lab k)} {K : LTyR I Γ k}
    (hs : Scoped Sg 𝓔 True (.lab μ M s K)) (hm : Mode.Below μ' μ)
    (ht : On Sg 𝓔 NoReplace (.lab μ' L t M)) : Der Sg 𝓔 (.lab μ' L (s.ssubst t) K) := by
  have h := stoupOK g f (scopedThen a rep hs).1 μ' l₀ L t Assn.emp hm
    (by simpa only [LTyR.star_emp] using ht)
  rwa [LTyR.star_emp] at h

/-- **(S4) Substitution for the stoup, for equations**, in a region.  From `t = t' : M` and
`r = r' : P`, with the typings of the four terms: `r[t/k'] = r'[t'/k'] : P`.  The typings are
hypotheses: a derivation of an equation does not give them, since an equation does not depend on
the effects of its label types (the rule `eff`). -/
theorem ssubst_eqReg (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {t' : RTm I Γ l₀ (.lab l)} {r r' : RTm I Γ l .reg}
    {P : Assn I Γ} {ε ε' : 𝓔.E Γ} (ht : On Sg 𝓔 NoReplace (.lab .part L t M))
    (ht' : On Sg 𝓔 NoReplace (.lab .part L t' M)) (hr : Scoped Sg 𝓔 True (.reg .part M r P ε))
    (hr' : Scoped Sg 𝓔 True (.reg .part M r' P ε')) (et : Der Sg 𝓔 (.eqLab L t t' M))
    (er : Der Sg 𝓔 (.eqReg M r r' P)) :
    Der Sg 𝓔 (.eqReg L (r.ssubst t) (r'.ssubst t') P) :=
  .transReg (.symmReg (.stoupBetaReg (.sletReg (toDer ht) (scoped_der hr))
      (ssubst_reg g f a rep hr (Mode.Below.refl _) ht)))
    (.transReg (.congSletReg et er) (.stoupBetaReg (.sletReg (toDer ht') (scoped_der hr'))
      (ssubst_reg g f a rep hr' (Mode.Below.refl _) ht')))

/-- **(S4) Substitution for the stoup, for equations**, in a label term.  From `t = t' : M` and
`s = s' : K`, with the typings of the four terms: `s[t/k'] = s'[t'/k'] : K`. -/
theorem ssubst_eqLab (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {t' : RTm I Γ l₀ (.lab l)} {s s' : RTm I Γ l (.lab k)}
    {K : LTyR I Γ k} (ht : On Sg 𝓔 NoReplace (.lab .part L t M))
    (ht' : On Sg 𝓔 NoReplace (.lab .part L t' M)) (hs : Scoped Sg 𝓔 True (.lab .part M s K))
    (hs' : Scoped Sg 𝓔 True (.lab .part M s' K)) (et : Der Sg 𝓔 (.eqLab L t t' M))
    (es : Der Sg 𝓔 (.eqLab M s s' K)) :
    Der Sg 𝓔 (.eqLab L (s.ssubst t) (s'.ssubst t') K) :=
  .transLab (.symmLab (.stoupBetaLab (.sletLab (toDer ht) (scoped_der hs))
      (ssubst_lab g f a rep hs (Mode.Below.refl _) ht)))
    (.transLab (.congSletLab et es) (.stoupBetaLab (.sletLab (toDer ht') (scoped_der hs'))
      (ssubst_lab g f a rep hs' (Mode.Below.refl _) ht')))

end SSA.BaseStructure.Proofs
