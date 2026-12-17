module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaEta.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaEta

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaEta.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

theorem CRule.noRoInv_of_isLabFormer (c : CRule) (h : c.isLabFormer = true) :
    CRule.NoRoInv c := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

theorem CTm.labBot {R : Bool → CRule → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hE : ∀ b, ¬ R b .eqEffectReg)
    (hE' : ∀ b, ¬ R b .eqEffectLab)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} (t : CTm T Γ ξ l P) : LabBot 𝒪 𝓔 Ax R t :=
  CTm.proof_labBot hS hF hE hE' t

theorem CDerOn.lab_of_isBot {R : Bool → CRule → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hE : ∀ b, ¬ R b .eqEffectReg)
    (hE' : ∀ b, ¬ R b .eqEffectLab)
    {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l} (t : CTm T Γ ξ l (.lab k))
    {M : LTyR T.parts Γ k} (hM : M.IsBot) : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) :=
  CDerOn.proof_lab_of_isBot hS hF hE hE' t hM

section Eta

variable {R : Bool → CRule → Prop} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.arr_eta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hF : ∀ c, c.isLabFormer = true → R false c) (hI : CRule.NoRo R)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : ArrEta 𝒪 𝓔 Ax R μ L t M :=
  GenLab.proof_arr_eta_aux hS hF hI hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : CRule.NoRo R)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.arr_eta (hF : ∀ c, c.isLabFormer = true → R false c) {A : S.Ty}
    {t : CTm T Γ ξ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ L t (.arr A P φ)) :=
  GenLab.arr_eta_aux hS hF hI hE hE' (h.gen_lab hS hI hE hE') t rfl

omit hI in
theorem CDerOn.arr_eta_inv (ha : R false .app) (hl : R false .lam) {A : S.Ty}
    {t : CTm T Γ ξ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx} (ε : 𝓔.E (A :: Γ))
    (h₁ : φ.le (𝓔.fx ε)) (h₂ : (𝓔.fx ε).le φ)
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t (.arr A P φ))) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  CDerOn.proof_arr_eta_inv hS hE hE' ha hl ε h₁ h₂ h

theorem CDerOn.arrEta_left (hF : ∀ c, c.isLabFormer = true → R false c) {b : Bool}
    (hc : R b .arrEta)
    {A : S.Ty} {t : CTm T Γ ξ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab .part L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOn 𝒪 𝓔 Ax R (.eqLab b L (.lam (.app t.wk (.var .z))) t (.arr A P φ)) :=
  .arrEta hc h (h.arr_eta hS hI hE hE' hF)

omit hI in
theorem CDerOn.arrEta_right {b : Bool} (hc : R b .arrEta) (ha : R false .app)
    (hl : R false .lam) {A : S.Ty} {t : CTm T Γ ξ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx}
    (ε : 𝓔.E (A :: Γ))
    (h₁ : φ.le (𝓔.fx ε)) (h₂ : (𝓔.fx ε).le φ)
    (h : CDerOn 𝒪 𝓔 Ax R (.lab .part L t (.arr A P φ))) :
    CDerOn 𝒪 𝓔 Ax R (.eqLab b L (.lam (.app t.wk (.var .z))) t (.arr A P φ)) :=
  .arrEta hc (h.arr_eta_inv hS hE hE' ha hl ε h₁ h₂) h

end Eta

end Ref

end SSA.V029ee33c
