module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EraseEq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseEq.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 𝒟 W}

open Ref

namespace LTm

variable {T : ThrModel I.toInterpretation 𝒩} {Γ Γ' Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Γ'} {L : S.LTy}
    {P : S.CTy}

theorem proof_embTo_ren (u : LTm S Δ L P) (ρ : Ren Δ ξ.ctx) (τ : MRen ξ ζ) :
    (LTm.embTo T u ξ ρ).ren τ = LTm.embTo T u ζ (ρ.comp τ.val) := by
  induction u generalizing Γ Γ' with
  | stoup => rfl
  | top => rfl
  | _ => simp_all [LTm.embTo, Ref.CTm.ren, Tm.ren_ren, Ren.lift_comp]

theorem proof_embTo_wkG {A : S.Ty} (u : LTm S Δ L P) (ρ : Ren Δ ξ.ctx) :
    (LTm.embTo T u ξ ρ).wkG (A := A) = LTm.embTo T u ξ.g ρ := by
  rw [CTm.wkG, proof_embTo_ren, MRen.wkG_val]
  rfl

theorem proof_embAt_wkG {A : S.Ty} (u : LTm S ξ.ctx L P) :
    (LTm.embAt T ξ u).wkG (A := A) = LTm.embAt T (ξ.g (A := A)) u :=
  proof_embTo_wkG u _

end LTm

namespace Ref

variable {T : ThrModel I.toInterpretation 𝒩}

section Steps

variable {Rel : CTmRel T} {Γ Γ' : Ctx S} {ξ : Comp Γ} {ξ' : Comp Γ'} {l l' : S.LTy}
  {P P' : S.CTy}

theorem CTm.Steps.proof_trans {u u' u'' : CTm T Γ ξ l P} (h : CTm.Steps Rel u u')
    (h' : CTm.Steps Rel u' u'') : CTm.Steps Rel u u'' := by
  induction h' with
  | refl => exact h
  | tail _ hc ih => exact .tail ih hc

theorem CTm.Steps.proof_map (f : CTm T Γ ξ l P → CTm T Γ' ξ' l' P')
    (hf : ∀ u u', CTm.Cong Rel u u' → CTm.Cong Rel (f u) (f u')) {u u' : CTm T Γ ξ l P}
    (h : CTm.Steps Rel u u') : CTm.Steps Rel (f u) (f u') := by
  induction h with
  | refl => exact .refl _
  | tail _ hc ih => exact .tail ih (hf _ _ hc)

end Steps

theorem ThrModel.proof_acts_act (T : ThrModel I.toInterpretation 𝒩) (f : S.EOp) (a : I.ty (S.esrc f)) :
    Machine.Acts T.RealNode (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f a)) := by
  show Machine.Acts T.RealNode (Tree.thrF (Tree.node _ Tree.ret))
  rw [Tree.thrF_node]
  exact Machine.Acts.node_intro ⟨f, a, rfl⟩ fun b =>
    (Tree.thrF_ret (𝔸 := 𝔸) (Fml := T.Fml) (S := I.sig) b).symm ▸ Machine.Acts.ret T.RealNode _

theorem _root_.SSA.Designated.LTm.proof_den_embTo_real :
    {Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (u : LTm S Δ l P) → {Γ : Ctx S} → (ξ : Comp Γ) →
    (ρ : Ren Δ ξ.ctx) → (γ : I.env Γ) → CSemReal T l P ((LTm.embTo T u ξ ρ).den γ)
  | _, _, _, .stoup, _, _, _, _ => fun e => Machine.Acts.ret _ e
  | _, _, _, .fst t, _, ξ, ρ, γ => fun e => LTm.proof_den_embTo_real t ξ ρ γ (.inl e)
  | _, _, _, .snd t, _, ξ, ρ, γ => fun e => LTm.proof_den_embTo_real t ξ ρ γ (.inr e)
  | _, _, _, .pair t s, _, ξ, ρ, γ => fun e =>
      match e with
      | .inl e => LTm.proof_den_embTo_real t ξ ρ γ e
      | .inr e => LTm.proof_den_embTo_real s ξ ρ γ e
  | _, _, _, .top, _, _, _, _ => fun e => e.elim
  | _, _, _, .lam r, _, ξ, ρ, γ => fun a => LTm.proof_den_embTo_real r ξ.c ρ.lift (γ, a)
  | _, _, _, .fix s t, _, ξ, ρ, γ => fun e => by
      simp only [LTm.embTo, CTm.den]
      exact (Machine.Acts.dagger (fun x => LTm.proof_den_embTo_real t ξ ρ γ x) e).bind
        (LTm.proof_den_embTo_real s ξ ρ γ)
  | _, _, _, .app t v, _, ξ, ρ, γ => by
      simp only [LTm.embTo, CTm.den]
      exact LTm.proof_den_embTo_real t ξ ρ γ _
  | _, _, _, .let_ v r, _, ξ, ρ, γ => by
      simp only [LTm.embTo, CTm.den]
      exact LTm.proof_den_embTo_real r ξ.c ρ.lift (γ, _)
  | _, _, _, .op f v r, _, ξ, ρ, γ => by
      simp only [LTm.embTo, CTm.den]
      exact (T.proof_acts_act f _).bind fun a => LTm.proof_den_embTo_real r ξ.c ρ.lift (γ, a)
  | _, _, _, .letpair v r, _, ξ, ρ, γ => by
      simp only [LTm.embTo, CTm.den]
      exact LTm.proof_den_embTo_real r ξ.c.c ρ.lift.lift ((γ, _), _)
  | _, _, _, .case v r₁ r₂, _, ξ, ρ, γ => by
      simp only [LTm.embTo, CTm.den]
      cases hv : I.val (Tm.lg (c := ξ) (v.ren ρ)) γ with
      | inl a => exact LTm.proof_den_embTo_real r₁ ξ.c ρ.lift (γ, a)
      | inr b => exact LTm.proof_den_embTo_real r₂ ξ.c ρ.lift (γ, b)
  | _, _, _, .abort v, _, ξ, ρ, γ => (I.val (Tm.lg (c := ξ) (v.ren ρ)) γ).elim
  | _, _, .lab _, .slet t u, _, ξ, ρ, γ => fun e => by
      simp only [LTm.embTo, CTm.den]
      exact (LTm.proof_den_embTo_real u ξ ρ γ e).bind (LTm.proof_den_embTo_real t ξ ρ γ)
  | _, _, .reg, .slet t u, _, ξ, ρ, γ => by
      simp only [LTm.embTo, CTm.den]
      have h1 : Machine.Acts T.RealNode ((LTm.embTo T u ξ ρ).den γ) := LTm.proof_den_embTo_real u ξ ρ γ
      exact h1.bind (LTm.proof_den_embTo_real t ξ ρ γ)

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem CTm.proof_erase_steps {P : S.CTy} {t : CTm T Γ ξ l P} {u : LTm S ξ.ctx l P}
    (h : t.erase = some u) : CTm.Steps CTm.ObsDiscard t (LTm.embAt T ξ u) := by
  induction t with
  | stoup => cases h; exact .refl _
  | top => cases h; exact .refl _
  | abort v =>
    cases h
    simp only [LTm.embAt, LTm.embTo, Tm.ren_id]
    exact .refl _
  | fst t ih =>
    simp only [CTm.erase, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    exact (ih ht).proof_map _ fun _ _ => .fst
  | snd t ih =>
    simp only [CTm.erase, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    exact (ih ht).proof_map _ fun _ _ => .snd
  | pair t s iht ihs =>
    simp only [CTm.erase, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, s', hs, rfl⟩ := h
    exact ((iht ht).proof_map (fun x => CTm.pair x s) fun _ _ => .pairL s).proof_trans
      ((ihs hs).proof_map _ fun _ _ => .pairR _)
  | lam r ih =>
    simp only [CTm.erase, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    simp only [LTm.embAt, LTm.embTo, Ren.lift_id]
    exact (ih hr).proof_map _ fun _ _ => .lam
  | fix s t ihs iht =>
    simp only [CTm.erase, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨s', hs, t', ht, rfl⟩ := h
    exact ((ihs hs).proof_map (fun x => CTm.fix x t) fun _ _ => .fixL t).proof_trans
      ((iht ht).proof_map _ fun _ _ => .fixR _)
  | app t v ih =>
    simp only [CTm.erase, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    simp only [LTm.embAt, LTm.embTo, Tm.ren_id]
    exact (ih ht).proof_map (fun x => CTm.app x v) fun _ _ => .app v
  | let_ v r ih =>
    simp only [CTm.erase, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    simp only [LTm.embAt, LTm.embTo, Tm.ren_id, Ren.lift_id]
    exact (ih hr).proof_map _ fun _ _ => .let_ v
  | op f v r ih =>
    simp only [CTm.erase, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    simp only [LTm.embAt, LTm.embTo, Tm.ren_id, Ren.lift_id]
    exact (ih hr).proof_map _ fun _ _ => .op f v
  | letpair v r ih =>
    simp only [CTm.erase, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    simp only [LTm.embAt, LTm.embTo, Tm.ren_id, Ren.lift_id]
    exact (ih hr).proof_map _ fun _ _ => .letpair v
  | case v r₁ r₂ ih₁ ih₂ =>
    simp only [CTm.erase, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, h₁, b, h₂, rfl⟩ := h
    simp only [LTm.embAt, LTm.embTo, Tm.ren_id, Ren.lift_id]
    exact ((ih₁ h₁).proof_map (fun x => CTm.case v x r₂) fun _ _ => .caseL v r₂).proof_trans
      ((ih₂ h₂).proof_map _ fun _ _ => .caseR v _)
  | slet t u iht ihu =>
    simp only [CTm.erase, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, u', hu, rfl⟩ := h
    exact ((iht ht).proof_map (fun x => CTm.slet x u) fun _ _ => .sletL u).proof_trans
      ((ihu hu).proof_map _ fun _ _ => .sletR _)
  | observe A Q r ih =>
    have hr : CTm.Steps CTm.ObsDiscard r (LTm.embAt T (Comp.g (A := A) _) u) := ih h
    rw [← LTm.proof_embAt_wkG] at hr
    exact .tail (hr.proof_map _ fun _ _ => .observe A Q) (.base (.mk A Q _))
  | fork _ _ _ _ => cases h
  | join _ _ => cases h
  | detach _ _ => cases h
  | newlock _ _ => cases h
  | acquire _ _ => cases h
  | release _ _ => cases h
  | destroy _ _ => cases h

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}
    {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) {ν : Mode}

section Follows

include hS hI hE hE'

theorem CTm.ObsDiscard.proof_follows :
    ∀ j : CJudg T 𝓔, CDerOn Sg 𝓔 Ax R j → j.Follows Sg Ax R b ν CTm.ObsDiscard
  | .reg μ L r P ε, h => fun hν r' hr => by
    have hp := h.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e
    have hn := h.toMode_reg (hS _ rfl) hν
    cases hr with
    | mk A Q r₀ =>
      exact ⟨.law (Ty := fun _ => False) (.observeDiscard Q r') (fun _ h => h.elim) hp.toCDer
        (hp.observe_discard hS hI hE hE').toCDer, ε, hn.observe_discard hS hI hE hE',
        Fx.le_refl _⟩
  | .lab μ L t M, _ => fun _ t' hr => nomatch hr
  | .eqReg _ _ _ _ _, _ => trivial
  | .eqLab _ _ _ _ _, _ => trivial

end Follows

end Ref

end SSA.Designated
