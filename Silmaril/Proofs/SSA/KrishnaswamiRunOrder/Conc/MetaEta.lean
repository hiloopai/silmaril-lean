module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaEta.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaEta.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

theorem CTm.proof_labBot {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} (t : CTm T Γ ξ l P) : LabBot Sg 𝓔 Ax R t := by
  induction t with
  | stoup => intro μ L M hM; exact .subLab (hS _ rfl) μ (.stoup (hF _ rfl) μ) (SubD.of_isBot L hM)
  | @fst Γ ξ l M₁ M₂ t ih =>
    intro μ L M hM
    exact .fst (hF _ rfl) μ
      (ih μ L (.prod M (LTyR.botOf _ _ Fx.one M₂)) ⟨hM, LTyR.isBot_botOf _ _⟩)
  | @snd Γ ξ l M₁ M₂ t ih =>
    intro μ L M hM
    exact .snd (hF _ rfl) μ
      (ih μ L (.prod (LTyR.botOf _ _ Fx.one M₁) M) ⟨LTyR.isBot_botOf _ _, hM⟩)
  | pair t s iht ihs =>
    intro μ L M hM
    cases M with
    | prod M₁ M₂ => exact .pair (hF _ rfl) μ (iht μ L M₁ hM.1) (ihs μ L M₂ hM.2)
  | top => intro μ L M hM; cases M; exact .top (hF _ rfl) μ
  | lam r _ =>
    intro μ L M hM
    cases M with
    | arr _ P φ =>
      exact .subLab (hS _ rfl) μ (.lam (hF _ rfl) μ (.of_bot (ε := 𝓔.one) hS hM)) (.bot hM)
  | @fix Γ ξ l l' k s t ihs iht =>
    intro μ L M hM
    have hK := LTyR.isBot_botOf (I := T.parts) (Γ := Γ) Fx.one l'
    cases μ with
    | part =>
      exact .fix (hF _ rfl) (ihs .part L _ hK) (iht .part (.prod (LTyR.botOf _ _ Fx.one l') M) M hM)
    | tot =>
      have h₁ := (iht .tot (LTyR.botOf _ _ Fx.one (.prod l' k)) M hM).wkG_typing (hS _ rfl) hE hE'
        trivial .unit
      have hρ : ∀ (π : FinPerm 𝔸) (m n : T.parts.ty .unit), (fun _ _ => False) m n →
          (fun _ _ => False) (π • m) (π • n) := fun _ _ _ h => h
      exact .subLab (hS _ rfl) .tot
        (.fixTotal (hF _ rfl) (O := .unit) (M := M.wk) (fun _ _ => False) hρ
          ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩ (ihs .tot L _ hK)
          (.narrowLab (hS _ rfl) .tot h₁ (SubD.of_isBot _ (LTyR.isBot_botOf _ _).wk)))
        (SubD.of_isBot _ hM)
  | @slet Γ ξ l k P t u iht ihu =>
    cases P with
    | reg => exact trivial
    | lab k' =>
      intro μ L M hM
      exact .sletLab (hF _ rfl) μ (iht μ L _ (LTyR.isBot_botOf Fx.one k)) (ihu μ _ M hM)
  | _ => exact trivial

theorem CDerOn.proof_lab_of_isBot {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l} (t : CTm T Γ ξ l (.lab k))
    {M : LTyR T.parts Γ k} (hM : M.IsBot) : CDerOn Sg 𝓔 Ax R (.lab μ L t M) :=
  CTm.proof_labBot hS hF hE hE' t μ L M hM

section Eta

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.proof_arr_eta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : ArrEta Sg 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ ξ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨P₀, ε₀, rfl, h₀⟩ := CStep.lam_inv hc hs
    cases hM with
    | arr hP hφ =>
      intro t ht
      subst ht
      rcases h₀.app_inv hS hI hE hE' with hb | ⟨P', φ', hP', hφ', ht'⟩
      · exact .proof_lab_of_isBot hS hF hE hE' t fun γ w hw => hb γ (hP γ hw)
      · refine (CDerOn.exLab (hS _ rfl) _
            (ht'.ghost_lab (hS _ rfl) (hS _ rfl) hE hE')).block_lab hS hμ hL
          (.arr (fun γ w hw => ?_) (hφ'.trans hφ))
        obtain ⟨γ, a⟩ := γ
        have h := hP' (γ, a) (hP _ hw)
        change w ∈ P'.sat ((γ, a), T.parts.val (.var .z) (γ, a)) at h
        rw [Interpretation.val_var] at h
        exact ⟨a, h⟩
    | bot hb =>
      intro t _
      exact .proof_lab_of_isBot hS hF hE hE' t hb
  | @meet Γ ξ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    cases M₁ with
    | arr _ P₁ φ₁ =>
      cases M₂ with
      | arr _ P₂ φ₂ =>
        cases hM with
        | arr hP hφ =>
          intro t ht
          exact .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ (ih₁ t ht) (ih₂ t ht)) (.arr hP hφ)
        | bot hb =>
          intro t _
          exact .proof_lab_of_isBot hS hF hE hE' t hb
  | @ex Γ ξ l k μ L t A M M₀ hg hM ih =>
    cases t <;> try exact trivial
    cases M₀ with
    | arr _ P₀ φ₀ =>
      cases hM with
      | arr hP hφ =>
        intro t ht
        subst ht
        have e : (CTm.app t.wk (.var .z)).ren (MRen.wkG (A := A)).liftC
            = .app (t.wkG (A := A)).wk (.var .z) := by
          show CTm.app ((t.ren MRen.wkC).ren MRen.wkG.liftC) _ =
            CTm.app ((t.ren MRen.wkG).ren MRen.wkC) _
          rw [CTm.ren_ren, CTm.ren_ren]
          rfl
        exact .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ (ih t.wkG e)) (.arr hP hφ)
      | bot hb =>
        intro t _
        exact .proof_lab_of_isBot hS hF hE hE' t hb

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

omit hI in
theorem CDerOn.proof_arr_eta_inv (ha : R false .app) (hl : R false .lam) {A : S.Ty}
    {t : CTm T Γ ξ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx} (ε : 𝓔.E (A :: Γ))
    (h₁ : φ.le (𝓔.fx ε)) (h₂ : (𝓔.fx ε).le φ)
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t (.arr A P φ))) :
    CDerOn Sg 𝓔 Ax R (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) := by
  have hw : CDerOn Sg 𝓔 Ax R (.lab μ L.wk (t.wk (A := A)) (LTyR.wk (.arr A P φ))) :=
    h.wk_typing (hS _ rfl) hE hE' trivial A
  have hb := CDerOn.app ha _ (ε := ε) hw (.var .z) h₁
  refine .subLab (hS _ rfl) _ (.lam hl _ (.conseq (hS _ rfl) _ hb fun γ w hw => ?_))
    (.arr (fun _ _ h => h) h₂)
  obtain ⟨γ, a⟩ := γ
  show w ∈ P.sat (γ, T.parts.val (.var .z) (γ, a))
  rw [Interpretation.val_var]
  exact hw

end Eta

end Ref

end SSA.RunOrder
