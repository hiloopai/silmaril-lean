module

public import Silmaril.Proofs.SSA.BasePreservation.ValueExpansion.Guard

/-! Follow a regular typing through changes of pure arguments. This
adapts the base framing argument to two instances of a sequential term. -/

public section

namespace SSA.BasePreservation.ValueExpansion.Proofs
open Ref SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)}
local notation "D" => Der S (HeapTypicality.effects N)

private def Changes (S : Specs (model N)) : Site.J N → Prop
  | .reg m L r P ε => ∀ {Δ} (u : Reg sig Δ _) σ τ F, r = (embed (model N) u).subst σ → Agree F σ τ →
      Der S (HeapTypicality.effects N) (.reg m (L.star F) ((embed (model N) u).subst τ) (P.star F) ε)
  | .lab m L r M => ∀ {Δ} (u : Lbl sig Δ _ _) σ τ F, r = (embed (model N) u).subst σ → Agree F σ τ →
      Der S (HeapTypicality.effects N) (.lab m (L.star F) ((embed (model N) u).subst τ) (M.star F))
  | _ => True

private theorem action {Γ Δ : Ctx sig} {f : sig.EOp} (v : Tm sig .pure Δ (sig.esrc f))
    (e : Tm sig .pure Γ (S.sp f).G) {σ τ : Subst Δ Γ} {H : Assn (model N) Γ}
    (a : Agree H σ τ) :
    ((S.sp f).preAt (v.subst σ) e).star H = ((S.sp f).preAt (v.subst τ) e).star H ∧
    ((S.sp f).postAt (v.subst σ) e).star H.wk = ((S.sp f).postAt (v.subst τ) e).star H.wk := by
  constructor
  · apply same_star
    intro γ he
    simp only [Spec.preAt, value a v γ he]
  · apply same_star
    rintro ⟨γ, x⟩ he
    simp only [Spec.postAt, value a v γ he]

set_option maxHeartbeats 2400000 in
private theorem changes {j : Site.J N} (d : On S (HeapTypicality.effects N) Regular j) : Changes S j := by
  induction d
  all_goals try exact trivial
  case roInv => exact ((show Regular .roInv by assumption).1 rfl).elim
  case eqEffectReg => exact ((show Regular .eqEffectReg by assumption).2.1 rfl).elim
  case eqEffectLab => exact ((show Regular .eqEffectLab by assumption).2.2 rfl).elim
  all_goals intro Δ u σ τ F h a
  case forgetLab ih => exact .forgetLab (ih u σ τ F h a)
  case subLab hp ih => exact .subLab (ih u σ τ F h a) (hp.star F)
  case narrowLab hp ih => exact .narrowLab (ih u σ τ F h a) (hp.star F)
  case meet ih ik =>
    rw [LTyR.meet_star]
    exact .meet (ih u σ τ F h a) (ik u σ τ F h a)
  case frameLab G ih =>
    rw [LTyR.star_assoc, LTyR.star_assoc]
    exact ih u σ τ _ h (frame a G)
  case exLab ih =>
    rw [LTyR.ex_star]
    apply Der.exLab
    rw [LTyR.wk_star, wk_template]
    exact ih u _ _ _ (by rw [h, wk_template]) (wk a)
  case thenLab φ ih =>
    rw [LTyR.seq_star, LTyR.seq_star]
    exact .thenLab (ih u σ τ F h a) φ
  case forgetReg ih => exact .forgetReg (ih u σ τ F h a)
  case conseq hp ih => exact .conseq (ih u σ τ F h a) (Assn.star_mono_left hp F)
  case narrowReg hp ih => exact .narrowReg (ih u σ τ F h a) (hp.star F)
  case subEffectReg he ih => exact .subEffectReg (ih u σ τ F h a) he
  case thenReg δ ih =>
    rw [LTyR.seq_star]
    exact .thenReg (ih u σ τ F h a) δ
  case or ih ik =>
    rw [Assn.or_star_eq]
    exact .or (ih u σ τ F h a) (ik u σ τ F h a)
  case frameReg G ih =>
    rw [LTyR.star_assoc, SSA.Std.star_assoc]
    exact ih u σ τ _ h (frame a G)
  case exReg ih =>
    rw [SSA.Std.ex_star]
    apply Der.exReg
    rw [LTyR.wk_star, wk_template]
    exact ih u _ _ _ (by rw [h, wk_template]) (wk a)
  case bot => rw [Assn.bot_star_eq]; exact .bot
  all_goals cases u <;> cases h
  case stoup.stoup => exact .stoup
  case top.top => exact .top
  case fst.fst u _ ih => exact .fst (ih u σ τ F rfl a)
  case snd.snd u _ ih => exact .snd (ih u σ τ F rfl a)
  case pair.pair u v _ ih _ ik => exact .pair (ih u σ τ F rfl a) (ik v σ τ F rfl a)
  case sletLab.slet u v _ ih _ ik => exact .sletLab (ih u σ τ F rfl a) (ik v σ τ F rfl a)
  case sletReg.slet u v _ ih _ ik => exact .sletReg (ih u σ τ F rfl a) (ik v σ τ F rfl a)
  case fix.fix u v _ ih _ ik => exact .fix (ih u σ τ F rfl a) (ik v σ τ F rfl a)
  case lam.lam r _ ih =>
    have b := ih r _ _ _ rfl (lift a)
    rw [← LTyR.wk_star] at b
    exact .lam b
  case fixTotal.fix ρ hr wf u v _ ih _ ik =>
    have b := ik v _ _ _ (wk_template v σ) (wk a)
    simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk, ← wk_template] at b
    rw [LTyR.ex_star]
    exact .fixTotal ρ hr wf (ih u σ τ F rfl a) b
  case abort.abort v => exact .abort (v.subst τ)

  case app.app P _ _ hp v u _ ih =>
    have b := Der.app (ih u σ τ F rfl a) (v.subst τ) hp
    have eq : (P.subst (v.subst σ)).star F = (P.subst (v.subst τ)).star F := by
      apply same_star
      intro γ he
      simp only [Assn.subst, value a v γ he]
    rw [eq]
    exact b
  case let_.let_ P _ v u _ ih =>
    have b := ih u _ _ _ rfl (lift a)
    have eq : (P.wk.and (Assn.eqTop (v.subst σ))).star F.wk = (P.wk.and (Assn.eqTop (v.subst τ))).star F.wk := by
      apply same_star
      rintro ⟨γ, x⟩ he
      simp only [Assn.and, Assn.eqTop, Assn.pure, value a v γ he]
    rw [eq, ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at b
    exact .let_ b
  case letpair.letpair P _ v u _ ih =>
    have b := ih u _ _ _ rfl (lift (lift a))
    have eq : (P.wk.wk.and (Assn.pairTop (v.subst σ))).star F.wk.wk =
        (P.wk.wk.and (Assn.pairTop (v.subst τ))).star F.wk.wk := by
      apply same_star
      rintro ⟨⟨γ, x⟩, y⟩ he
      simp only [Assn.and, Assn.pairTop, Assn.pure, value a v γ he]
    rw [eq, ← LTyR.wk_star, ← LTyR.wk_star, ← Assn.pure_wk₂_eq (Assn.isPure_pairTop _)] at b
    exact .letpair b
  case case.case P _ _ u w v _ ih _ ik =>
    have b := ih u _ _ _ rfl (lift a)
    have c := ik w _ _ _ rfl (lift a)
    have inl : (P.wk.and (Assn.inlTop (v.subst σ))).star F.wk = (P.wk.and (Assn.inlTop (v.subst τ))).star F.wk := by
      apply same_star
      rintro ⟨γ, x⟩ he
      simp only [Assn.and, Assn.inlTop, Assn.pure, value a v γ he]
    rw [inl, ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inlTop _)] at b
    have inr : (P.wk.and (Assn.inrTop (v.subst σ))).star F.wk = (P.wk.and (Assn.inrTop (v.subst τ))).star F.wk := by
      apply same_star
      rintro ⟨γ, x⟩ he
      simp only [Assn.and, Assn.inrTop, Assn.pure, value a v γ he]
    rw [inr, ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inrTop _)] at c
    exact .case b c
  case op.op f e G ε v r _ ih =>
    have b := ih r _ _ _ rfl (lift a)
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at b
    rw [SSA.Std.star_assoc]
    obtain ⟨p, q⟩ := action v e (frame a G)
    rw [p]
    rw [q] at b
    exact .op (𝓔 := HeapTypicality.effects N) (ε := ε) (v.subst τ) e b

  case opFresh.op f e G ε hf v r _ ih =>
    have b := ih r _ _ _ rfl (lift a)
    rw [← LTyR.wk_star, ← Assn.pure_assoc_wk_eq Assn.isPure_fresh] at b
    rw [SSA.Std.star_assoc]
    obtain ⟨p, q⟩ := action v e (frame a G)
    rw [p]
    rw [q] at b
    exact .opFresh (𝓔 := HeapTypicality.effects N) (ε := ε) (v.subst τ) e hf b

variable {Γ Δ : Ctx sig} {l k : sig.LTy} {m : Mode} {L : LTyR (model N) Γ l}
  {σ τ : Subst Δ Γ} {F : Assn (model N) Γ}

theorem frame_reg {u : Reg sig Δ l} {P : Assn (model N) Γ} {ε : Fx}
    (d : On S (HeapTypicality.effects N) Regular (.reg m L ((embed (model N) u).subst σ) P ε))
    (h : ∀ γ, (F.sat γ).Nonempty → (model N).substEnv σ γ = (model N).substEnv τ γ) :
    D (.reg m (L.star F) ((embed (model N) u).subst τ) (P.star F) ε) :=
  changes d u σ τ F rfl h

theorem frame_lab {u : Lbl sig Δ l k} {M : LTyR (model N) Γ k}
    (d : On S (HeapTypicality.effects N) Regular (.lab m L ((embed (model N) u).subst σ) M))
    (h : ∀ γ, (F.sat γ).Nonempty → (model N).substEnv σ γ = (model N).substEnv τ γ) :
    D (.lab m (L.star F) ((embed (model N) u).subst τ) (M.star F)) :=
  changes d u σ τ F rfl h

end SSA.BasePreservation.ValueExpansion.Proofs
