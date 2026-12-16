module

public import Silmaril.SSA.Krishnaswami.Conc.MetaEta.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEta.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

section Eta

variable {R : CRule → Prop} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.proof_arr_eta_aux (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : ArrEta Sg 𝓔 Ax R μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨P₀, ε₀, rfl, h₀⟩ := CStep.lam_inv hc hs
    cases hM with
    | arr hP hφ =>
      intro t ht
      subst ht
      rcases h₀.app_inv hS hI hE hE' with hb | ⟨P', φ', hP', hφ', ht'⟩
      · exact .inl fun γ w hw => hb γ (hP γ hw)
      · refine .inr ((CDerOn.exLab (hS _ rfl) _ ht').block_lab hS hμ hL
          (.arr (fun γ w hw => ?_) (hφ'.trans hφ)))
        obtain ⟨γ, a⟩ := γ
        have h := hP' (γ, a) (hP _ hw)
        change w ∈ P'.sat ((γ, a), T.parts.val (.var .z) (γ, a)) at h
        rw [Model.val_var] at h
        exact ⟨a, h⟩
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    cases M₁ with
    | arr _ P₁ φ₁ =>
      cases M₂ with
      | arr _ P₂ φ₂ =>
        cases hM with
        | arr hP hφ =>
          intro t ht
          rcases ih₁ t ht with b₁ | h₁
          · rcases ih₂ t ht with b₂ | h₂
            · exact .inl fun γ w hw => (hP γ hw).elim (fun h => b₁ γ h) fun h => b₂ γ h
            · exact .inr (.subLab (hS _ rfl) _ h₂ (.arr
                (fun γ w hw => (hP γ hw).elim (fun h => (b₁ γ h).elim) id)
                ((Fx.both_le_right φ₁ φ₂).trans hφ)))
          · rcases ih₂ t ht with b₂ | h₂
            · exact .inr (.subLab (hS _ rfl) _ h₁ (.arr
                (fun γ w hw => (hP γ hw).elim id fun h => (b₂ γ h).elim)
                ((Fx.both_le_left φ₁ φ₂).trans hφ)))
            · exact .inr (.subLab (hS _ rfl) _ (.meet (hS _ rfl) _ h₁ h₂) (.arr hP hφ))
  | @ex Γ l k μ L t A M M₀ hg hM ih =>
    cases t <;> try exact trivial
    cases M₀ with
    | arr _ P₀ φ₀ =>
      cases hM with
      | arr hP hφ =>
        intro t ht
        subst ht
        have e : (CTm.app t.wk (.var .z)).ren (Ren.wk (A := A)).lift
            = .app (t.wk (A := A)).wk (.var .z) := by
          show CTm.app ((t.ren Ren.wk).ren Ren.wk.lift) _ = CTm.app ((t.ren Ren.wk).ren Ren.wk) _
          rw [CTm.ren_ren, CTm.ren_ren]
          rfl
        rcases ih t.wk e with b | h
        · refine .inl fun γ w hw => ?_
          obtain ⟨y, hy⟩ := hP γ hw
          exact b _ hy
        · exact .inr (.subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ h) (.arr hP hφ))

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

omit hI in
theorem CDerOn.proof_arr_eta_inv (ha : R .app) (hl : R .lam) {A : S.Ty}
    {t : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx} (ε : 𝓔.E (A :: Γ))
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
  rw [Model.val_var]
  exact hw

end Eta

end Ref

end SSA
