module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaEta.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLift.Generic.MetaEta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaEta.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

theorem CTm.labBot {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} (t : CTm T Γ ξ l P) : LabBot 𝒪 𝓔 Ax R t :=
  Proofs.CTm.labBot hS hF hE hE' t

/-- **A label term has every type that cannot be entered**: every domain of the type entails `⊥`.
The regions under its `λ`s are typed by `⊥`, and the stoup by the rule of subtyping at a `⊥`
domain. -/
theorem CDerOn.lab_of_isBot {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l} (t : CTm T Γ ξ l (.lab k))
    {M : LTyR T.parts Γ k} (hM : M.IsBot) : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) :=
  Proofs.CDerOn.lab_of_isBot hS hF hE hE' t hM

section Eta

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.arr_eta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : ArrEta 𝒪 𝓔 Ax R μ L t M :=
  Proofs.GenLab.arr_eta_aux hS hF hI hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
include hS hI hE hE'

/-- **(S7), ⇒-η, from left to right**: `Γ | k : L ⊢ λx. t x : (x : A) ⇒ P ! φ` gives
`Γ | k : L ⊢ t : (x : A) ⇒ P ! φ`, for rules that have those of the formers of label terms. -/
theorem CDerOn.arr_eta (hF : ∀ c, c.isLabFormer = true → R false c) {A : S.Ty}
    {t : CTm T Γ ξ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ L t (.arr A P φ)) :=
  GenLab.arr_eta_aux hS hF hI hE hE' (h.gen_lab hS hI hE hE') t rfl

omit hI in
/-- **(S7), ⇒-η, from right to left**: `Γ | k : L ⊢ t : (x : A) ⇒ P ! φ` gives
`Γ | k : L ⊢ λx. t x : (x : A) ⇒ P ! φ`, if an effect has the predicates of `φ` exactly. -/
theorem CDerOn.arr_eta_inv (ha : R false .app) (hl : R false .lam) {A : S.Ty}
    {t : CTm T Γ ξ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx} (ε : 𝓔.E (A :: Γ))
    (h₁ : φ.le (𝓔.fx ε)) (h₂ : (𝓔.fx ε).le φ)
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t (.arr A P φ))) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  Proofs.CDerOn.arr_eta_inv hS hE hE' ha hl ε h₁ h₂ h

/-- The rule ⇒-η with the typing of the left side only. -/
theorem CDerOn.arrEta_left (hF : ∀ c, c.isLabFormer = true → R false c) {b : Bool}
    (hc : R b .arrEta)
    {A : S.Ty} {t : CTm T Γ ξ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab .part L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOn 𝒪 𝓔 Ax R (.eqLab b L (.lam (.app t.wk (.var .z))) t (.arr A P φ)) :=
  .arrEta hc h ((CDerOn.arr_eta (h := h)) hS hI hE hE' hF)

omit hI in
/-- The rule ⇒-η with the typing of the right side only, if an effect has the predicates of the
type exactly. -/
theorem CDerOn.arrEta_right {b : Bool} (hc : R b .arrEta) (ha : R false .app)
    (hl : R false .lam) {A : S.Ty} {t : CTm T Γ ξ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx}
    (ε : 𝓔.E (A :: Γ))
    (h₁ : φ.le (𝓔.fx ε)) (h₂ : (𝓔.fx ε).le φ)
    (h : CDerOn 𝒪 𝓔 Ax R (.lab .part L t (.arr A P φ))) :
    CDerOn 𝒪 𝓔 Ax R (.eqLab b L (.lam (.app t.wk (.var .z))) t (.arr A P φ)) :=
  .arrEta hc ((CDerOn.arr_eta_inv (h := h)) hS hE hE' ha hl ε h₁ h₂) h

end Eta

end SSA.V2cf150ea.Ref

namespace SSA.V60339516.Ref.CDerOn
export SSA.V2cf150ea.Ref.CDerOn (arrEta_left arrEta_right arr_eta arr_eta_inv lab_of_isBot)
end SSA.V60339516.Ref.CDerOn
