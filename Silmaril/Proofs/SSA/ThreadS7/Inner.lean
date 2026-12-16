module

public import Silmaril.SSA.ThreadS7.Defs
import Silmaril.SSA.ConcurrentSyntax.Thms

/-! # Recovering the input grade after independently typing a reduct

New proofs for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {A B : S.Ty} {μ : Mode} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {ε : E.E Γ}

private theorem noReg : ¬ CRule.NoRoInv .eqEffectReg := fun h => h.2.1 rfl
private theorem noLab : ¬ CRule.NoRoInv .eqEffectLab := fun h => h.2.2 rfl

private theorem exactRight {r s : CTm T Γ l .reg} {ν : Mode} {δ : E.E Γ}
    (law : CLaw E Ax (CDer Sg E Ax) false L r s P)
    (d : CDer Sg E Ax (.reg ν L r P ε)) (g : CDer Sg E Ax (.reg μ L s P δ)) :
    CDer Sg E Ax (.reg μ L s P ε) :=
  .eqEffectReg μ g (.symmReg (.law law (fun _ t => t)
    (d.toMode_reg (.part ν)) (g.toMode_reg (.part μ)))) (d.toMode_reg (.part ν))

private theorem exactLeft {r s : CTm T Γ l .reg} {ν : Mode} {δ : E.E Γ}
    (law : CLaw E Ax (CDer Sg E Ax) false L r s P)
    (d : CDer Sg E Ax (.reg ν L s P ε)) (g : CDer Sg E Ax (.reg μ L r P δ)) :
    CDer Sg E Ax (.reg μ L r P ε) :=
  .eqEffectReg μ g (.law law (fun _ t => t)
    (g.toMode_reg (.part μ)) (d.toMode_reg (.part ν))) (d.toMode_reg (.part ν))

/-- For an inner law and a typed left side, finding any typing of
the right side in the desired mode suffices to recover the original
effect. The source and target modes can differ. -/
theorem inner_right_iff {r s : CTm T Γ l .reg} {ν : Mode}
    (law : CLaw E Ax (CDer Sg E Ax) false L r s P)
    (d : CDer Sg E Ax (.reg ν L r P ε)) :
    CDer Sg E Ax (.reg μ L s P ε) ↔ ∃ δ, CDer Sg E Ax (.reg μ L s P δ) :=
  ⟨fun h => ⟨ε, h⟩, fun ⟨_, h⟩ => exactRight law d h⟩

/-- The corresponding rewrite test starting on the right. -/
theorem inner_left_iff {r s : CTm T Γ l .reg} {ν : Mode}
    (law : CLaw E Ax (CDer Sg E Ax) false L r s P)
    (d : CDer Sg E Ax (.reg ν L s P ε)) :
    CDer Sg E Ax (.reg μ L r P ε) ↔ ∃ δ, CDer Sg E Ax (.reg μ L r P δ) :=
  ⟨fun h => ⟨ε, h⟩, fun ⟨_, h⟩ => exactLeft law d h⟩

theorem arrow_beta {r : CTm T (A :: Γ) l .reg} {v : Tm S .pure Γ A}
    (bound : E.WkBound) (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.app (.lam r) v) P ε)) :
    CDer Sg E Ax (.reg μ L (r.subst₁ v) P ε) := by
  obtain ⟨_, g, _⟩ := d.arr_beta CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab bound
  have src := d.toCDer.toMode_reg (.part μ)
  exact .eqEffectReg μ g.toCDer (.symmReg (.arrBeta src (g.toCDer.toMode_reg (.part μ)))) src

private theorem replaceEmp {j : CJudg T E} (names : Function.Surjective I.ofName)
    (d : CDer Sg E Ax j) :
    ∀ {Γ : Ctx S} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r : CTm T (.base I.loc :: Γ) l .reg} {P : CAssn T Γ} {ε : E.E Γ},
      j = .reg μ L (.inhale (.base I.loc) Assn.emp r) P ε →
      CDer Sg E Ax (.reg μ L (.new r) P ε) := by
  induction d <;> intro Γ μ l L r P ε eq <;> cases eq
  case inhale d _ =>
    have src := CDer.inhale d
    rw [Std.liftA_emp, Std.emp_star] at d
    exact exactLeft (.newInhale _ names) src (.new _ (.conseq _ d (fun _ _ h => h.1)))
  case inhaleTotal d _ =>
    have src := CDer.inhaleTotal ‹_› d
    rw [Std.liftA_emp, Std.emp_star] at d
    exact exactLeft (.newInhale _ names) src (.new _ (.conseq _ d (fun _ _ h => h.1)))
  case bot => exact .bot _
  case conseq ih => exact .conseq _ (ih rfl) ‹_›
  case or a b => exact .or _ (a rfl) (b rfl)
  case narrowReg ih => exact .narrowReg _ (ih rfl) ‹_›
  case frameReg ih => exact .frameReg _ (ih rfl) _
  case exReg ih => exact .exReg _ (ih rfl)
  case forgetReg ih => exact .forgetReg (ih rfl)
  case subEffectReg ih => exact .subEffectReg _ (ih rfl) ‹_›
  case thenReg ih => exact .thenReg _ (ih rfl) _
  case roInv ih => exact .roInv _ (ih rfl) ‹_› _ _ _
  case eqEffectReg ih _ =>
    exact exactLeft (.newInhale _ names) (.eqEffectReg _ ‹_› ‹_› ‹_›) (ih rfl)

theorem inhale_to_new {r : CTm T (.base I.loc :: Γ) l .reg} (names : Function.Surjective I.ofName)
    (d : CDer Sg E Ax (.reg μ L (.inhale (.base I.loc) Assn.emp r) P ε)) :
    CDer Sg E Ax (.reg μ L (.new r) P ε) :=
  replaceEmp names d rfl

theorem new_discard_expand {r : CTm T Γ l .reg}
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε)) :
    CDer Sg E Ax (.reg μ L (.new r.wk) P ε) := by
  have body := d.wk_typing (CRule.noRoInv_of_isGen _ rfl) noReg noLab trivial (.base I.loc)
  exact exactLeft (.newDiscard r) d.toCDer (.new μ (.conseq μ body.toCDer (fun _ _ h => h.1)))

theorem inhale_exchange {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (hq : μ = .tot → Q.Avail) (hr : μ = .tot → R.Avail)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.inhale A Q (.inhale B (R.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale B R (.inhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε) := by
  have g := d.inhale_inhale CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab
    (by simp [CRule.NoRoInv]) (by simp [CRule.NoRoInv]) hq hr
  exact exactRight (.inhaleInhale r) d.toCDer g.toCDer

theorem exhale_exchange {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (env : E.LeEnv)
    (hq : ∀ γ, (Q.fam γ).Determinate) (hr : ∀ γ, (R.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.exhale A Q (.exhale B (R.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale B R (.exhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε) := by
  have g := d.exhale_exhale env CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab (by simp [CRule.NoRoInv]) hq hr
  exact exactRight (.exhaleExhale r hq hr) d.toCDer g.toCDer

theorem new_inhale_exchange {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (hq : μ = .tot → Q.Avail)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.new (.inhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.new (r.ren Ren.swap))) P ε) := by
  have g := d.new_comm_inhale CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab
    (by simp [CRule.NoRoInv]) (by simp [CRule.NoRoInv]) (by simp [CRule.NoRoInv]) hq
  exact exactRight (.newCommInhale r) d.toCDer g.toCDer

theorem new_exhale_exchange {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (env : E.LeEnv) (hq : ∀ γ, (Q.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.new (.exhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale A Q (.new (r.ren Ren.swap))) P ε) := by
  have g := d.new_comm_exhale env CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab
    (by simp [CRule.NoRoInv]) (by simp [CRule.NoRoInv]) hq
  exact exactRight (.newCommExhale r hq) d.toCDer g.toCDer

private theorem twice {p : S.CTy} (t : CTm T (B :: A :: Γ) l p) :
    (t.ren Ren.swap).ren Ren.swap = t := by
  have h : (Ren.swap (Γ := Γ) (A := A) (B := B)).comp Ren.swap = Ren.id _ := by
    funext C x
    cases x with
    | z => rfl
    | s y => cases y <;> rfl
  rw [CTm.ren_ren, h, ← CTm.subst_ofRen]
  exact ConcurrentSyntax.subst_id t

theorem inhale_exchange_back {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (hq : μ = .tot → Q.Avail) (hr : μ = .tot → R.Avail)
    (d : CDerOn Sg E Ax CRule.NoRoInv
      (.reg μ L (.inhale B R (.inhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.inhale B (R.ren Ren.wk.lift) r)) P ε) := by
  have g := inhale_exchange hr hq d
  rwa [twice] at g

theorem exhale_exchange_back {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (env : E.LeEnv)
    (hq : ∀ γ, (Q.fam γ).Determinate) (hr : ∀ γ, (R.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv
      (.reg μ L (.exhale B R (.exhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale A Q (.exhale B (R.ren Ren.wk.lift) r)) P ε) := by
  have g := exhale_exchange env hr hq d
  rwa [twice] at g

private theorem around {r : CTm T Γ l .reg} {Q : Assn I (A :: Γ)}
    (ha : μ = .tot → Q.Avail) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε)) :
    CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.inhale A Q (.exhale .unit Q.wk r.wk.wk)) P
      (E.seq E.inhale (E.seq E.exhale ε))) := by
  have wk := d.wk_typing (CRule.noRoInv_of_isGen _ rfl) noReg noLab trivial A
  have body := wk.wk_typing (CRule.noRoInv_of_isGen _ rfl) noReg noLab trivial .unit
  refine CDerOn.inhale_mode (by simp [CRule.NoRoInv]) (by simp [CRule.NoRoInv]) ha ?_
  rw [← CEffAlg.wk_seq_exhale]
  refine .exhale (by simp [CRule.NoRoInv]) μ .unit hd ?_
  exact .conseq (CRule.noRoInv_of_isGen _ rfl) _ body (fun _ _ h => h.1)

/-- Reintroduce an available transfer without an environment restriction on the effect order. -/
theorem cancellation_expand {r : CTm T Γ l .reg} {Q : Assn I (A :: Γ)}
    (ha : Q.Avail) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.exhale .unit Q.wk r.wk.wk)) P ε) :=
  exactLeft (.inhaleExhale r ha hd) d.toCDer (around (fun _ => ha) hd d).toCDer

/-- Reintroduce a fresh transfer. In total mode the pinned inhale rule
checks availability in every extended environment. -/
theorem fresh_cancellation_expand {r : CTm T Γ l .reg} {Q : Assn I (A :: .base I.loc :: Γ)}
    (ha : Q.AvailNu) (total : μ = .tot → Q.Avail)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε)) :
    CDer Sg E Ax (.reg μ L (.new (.inhale A Q (.exhale .unit Q.wk r.wk.wk.wk))) P ε) := by
  have wk := d.wk_typing (CRule.noRoInv_of_isGen _ rfl) noReg noLab trivial (.base I.loc)
  have g := (around total hd wk).toCDer
  rw [CEffAlg.wk_seq_exhale, CEffAlg.wk_seq_inhale] at g
  exact exactLeft (.newInhaleExhale r ha hd) d.toCDer (.new μ (.conseq μ g (fun _ _ h => h.1)))

/-- Factor a havoc typing through a residual frame. The body accepts
*every* compatible refill, which includes the original removed part. -/
theorem havoc_body {Q : Assn I Γ} {r : CTm T Γ l .reg} (env : E.LeEnv)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (CTm.havoc Q r) P ε)) :
    ∃ F, P.Entails ((liftA T Q).star F) ∧
      CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r ((liftA T Q).star F) ε) := by
  unfold CTm.havoc at d
  obtain ⟨ok, g⟩ := d.exhale_inv' env CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab
  have body := g.inhale_inv' CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab
  let X := Assn.exhaled (Q.wk (A := .unit)) P
  refine ⟨X.ex, ?_, ?_⟩
  · intro γ w hw
    obtain ⟨b, q, f, hq, hj⟩ := ok γ w hw
    exact ⟨q, f, hq, ⟨b, q, w, hq, hw, hj⟩, hj⟩
  · have k := CDerOn.exReg (CRule.noRoInv_of_isGen _ rfl) μ
      (CDerOn.exReg (CRule.noRoInv_of_isGen _ rfl) μ body)
    refine .conseq (CRule.noRoInv_of_isGen _ rfl) _ k ?_
    rintro γ w ⟨q, f, hq, ⟨b, hf⟩, hj⟩
    exact ⟨b, PUnit.unit, q, f, hq, hf, hj⟩

/-- Remove the leading havoc, for S7 typing only. In particular this
contracts both havocIdem and havocAbsorb. -/
theorem havoc_contract {Q : Assn I Γ} {r : CTm T Γ l .reg} (env : E.LeEnv)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (CTm.havoc Q r) P ε)) :
    CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε) := by
  obtain ⟨_, h, g⟩ := havoc_body env d
  exact .conseq (CRule.noRoInv_of_isGen _ rfl) μ g h

/-- A body typed at the whole refill domain admits a havoc prefix. -/
theorem havoc_frame {r : CTm T Γ l .reg} {Q : Assn I Γ} {F : CAssn T Γ}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (ha : μ = .tot → (Q.wk (A := .unit)).Avail)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r ((liftA T Q).star F) ε)) :
    CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (CTm.havoc Q r) ((liftA T Q).star F)
      (E.seq E.exhale (E.seq E.inhale ε))) := by
  have wk := d.wk_typing (CRule.noRoInv_of_isGen _ rfl) noReg noLab trivial .unit
  have body := wk.wk_typing (CRule.noRoInv_of_isGen _ rfl) noReg noLab trivial .unit
  refine .exhale (by simp [CRule.NoRoInv]) μ .unit hd ?_
  rw [← CEffAlg.wk_seq_inhale]
  refine .conseq (CRule.noRoInv_of_isGen _ rfl) _ (P := F.wk) ?_ (fun _ _ h => h.1)
  exact CDerOn.inhale_mode (by simp [CRule.NoRoInv]) (by simp [CRule.NoRoInv])
    (fun h δ w => ha h δ.1 w) body

/-- Prepend a stronger reset if it can be removed at the input.
Determinacy identifies its frame with the residual frame for Q. -/
theorem havoc_prepend {r : CTm T Γ l .reg} {Q Q' : Assn I Γ} (env : E.LeEnv)
    (ent : Q'.Entails Q) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (ha : μ = .tot → (Q'.wk (A := .unit)).Avail)
    (owns : P.Entails ((liftA T Q').star .top))
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (CTm.havoc Q r) P ε)) :
    CDer Sg E Ax (.reg μ L (CTm.havoc Q' (CTm.havoc Q r)) P ε) := by
  obtain ⟨F, h, g⟩ := havoc_body env d
  have lift : (liftA T Q').Entails (liftA T Q) := fun γ _ hp => ⟨ent γ hp.1, hp.2⟩
  have avail : μ = .tot → (Q.wk (A := .unit)).Avail := by
    intro tot γ w
    obtain ⟨a, p, hp, j⟩ := ha tot γ w
    exact ⟨a, p, ent γ hp, j⟩
  have pre : P.Entails ((liftA T Q').star F) := by
    intro γ w hw
    obtain ⟨p, f, hp, hf, j⟩ := h γ hw
    obtain ⟨p', f', hp', _, j'⟩ := owns γ hw
    have e := frame_eq_of_determinate (b := PUnit.unit) (b' := PUnit.unit)
      (hd γ) hp (lift γ hp') j j'
    exact ⟨p', f', hp', e ▸ hf, j'⟩
  have k := CDerOn.conseq (CRule.noRoInv_of_isGen _ rfl) μ
    (havoc_frame hd avail g) (Std.star_mono lift (.refl _))
  exact exactLeft (.havocAbsorb r ent hd) d.toCDer
    (.conseq μ (havoc_frame (Assn.determinate_of_entails ent.wk hd) ha k).toCDer pre)

/-- Reintroduce a terminating read-only computation whose result is
unused. Read-only invariance carries the original input to the continuation.
Law closure is used for weakening the unrestricted continuation. -/
theorem discard_expand {c : CTm T Γ (.arr A) .reg} {Q : CAssn T (A :: Γ)} {δ : E.E Γ}
    {r : CTm T Γ l .reg} (closed : CLaw.SubstClosed E Ax)
    (child : CDer Sg E Ax (.reg .tot (.arr A Q Fx.one) c P δ)) (ro : E.pred .ro δ)
    (d : CDer Sg E Ax (.reg μ L r P ε)) :
    CDer Sg E Ax (.reg μ L (.slet (.lam r.wk) c) P ε) := by
  have h := CDer.roInv μ (child.toMode_reg (fun _ => rfl)) ro P .emp ε
  rw [Std.star_emp] at h
  have g := CDer.lam μ (d.wk_reg closed A)
  have bind : CDer Sg E Ax (.lab μ L (.lam r.wk)
      ((((LTyR.arr A Q Fx.one).and P).star .emp).seq (E.fx ε))) := by
    refine .subLab _ g (.arr ?_ ?_)
    · rintro γ w ⟨p, _, ⟨_, hp⟩, rfl, hj⟩
      rwa [join_func hj (join_emp p)]
    · rw [E.fx_wk_eq]
      exact Fx.both_le_right _ _
  exact exactLeft (.discard r child ro) d (.conseq _ (.sletReg _ bind h) (fun _ _ e => ⟨e, e⟩))

end SSA.ThreadS7.Arguments
