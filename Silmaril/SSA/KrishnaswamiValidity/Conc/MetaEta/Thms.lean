module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaEta.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaEta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaEta.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

theorem CTm9BA.labBotGraded {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} (t : CTm9BA T Γ ξ l P) : Graded.LabBot Sg 𝓔 Ax R t :=
  CTm9BA.proof_labBotGraded hS hF hE hE' t

/-- **A label term has every type that cannot be entered**: every domain of the type entails `⊥`.
The regions under its `λ`s are typed by `⊥`, and the stoup by the rule of subtyping at a `⊥`
domain. -/
theorem Graded.CDerOn.lab_of_isBot {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} (t : CTm9BA T Γ ξ l (.lab k))
    {M : LTyRD16 T.parts Γ k} (hM : M.IsBot) : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M) :=
  Graded.CDerOn.proof_lab_of_isBot hS hF hE hE' t hM

section Eta

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}

theorem Graded.GenLab.arr_eta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : Graded.GenLab Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L t M) : Graded.ArrEta Sg 𝓔 Ax R μ L t M :=
  Graded.GenLab.proof_arr_eta_aux hS hF hI hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), ⇒-η, from left to right**: `Γ | k : L ⊢ λx. t x : (x : A) ⇒ P ! φ` gives
`Γ | k : L ⊢ t : (x : A) ⇒ P ! φ`, for rules that have those of the formers of label terms. -/
theorem Graded.CDerOn.arr_eta (hF : ∀ c, c.isLabFormer = true → R false c) {A : S.Ty}
    {t : CTm9BA T Γ ξ l (.lab (.arr A))} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t (.arr A P φ)) :=
  Graded.GenLab.arr_eta_aux hS hF hI hE hE' (h.gen_lab hS hI hE hE') t rfl

omit hI in
/-- **(S7), ⇒-η, from right to left**: `Γ | k : L ⊢ t : (x : A) ⇒ P ! φ` gives
`Γ | k : L ⊢ λx. t x : (x : A) ⇒ P ! φ`, if an effect has the predicates of `φ` exactly. -/
theorem Graded.CDerOn.arr_eta_inv (ha : R false .app) (hl : R false .lam) {A : S.Ty}
    {t : CTm9BA T Γ ξ l (.lab (.arr A))} {P : CAssnD16 T (A :: Γ)} {φ : Fx} (ε : 𝓔.E (A :: Γ))
    (h₁ : φ.le (𝓔.fx ε)) (h₂ : (𝓔.fx ε).le φ)
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t (.arr A P φ))) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  Graded.CDerOn.proof_arr_eta_inv hS hE hE' ha hl ε h₁ h₂ h

/-- The rule ⇒-η with the typing of the left side only. -/
theorem Graded.CDerOn.arrEta_left (hF : ∀ c, c.isLabFormer = true → R false c) {b : Bool}
    (hc : R b .arrEta)
    {A : S.Ty} {t : CTm9BA T Γ ξ l (.lab (.arr A))} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab .part L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqLab b L (.lam (.app t.wk (.var .z))) t (.arr A P φ)) :=
  .arrEta hc h (h.arr_eta hS hI hE hE' hF)

omit hI in
/-- The rule ⇒-η with the typing of the right side only, if an effect has the predicates of the
type exactly. -/
theorem Graded.CDerOn.arrEta_right {b : Bool} (hc : R b .arrEta) (ha : R false .app)
    (hl : R false .lam) {A : S.Ty} {t : CTm9BA T Γ ξ l (.lab (.arr A))} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    (ε : 𝓔.E (A :: Γ))
    (h₁ : φ.le (𝓔.fx ε)) (h₂ : (𝓔.fx ε).le φ)
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab .part L t (.arr A P φ))) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqLab b L (.lam (.app t.wk (.var .z))) t (.arr A P φ)) :=
  .arrEta hc (h.arr_eta_inv hS hE hE' ha hl ε h₁ h₂) h

end Eta

end Ref

end SSA
