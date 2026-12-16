module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaEta.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaEta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEta.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem CTm.labBot {R : CRuleRev → Prop} (hS : ∀ c, c.isGen = true → R c)
    (hF : ∀ c, c.isLabFormer = true → R c) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    {Γ : Ctx S} {l : S.LTy} {P : S.CTy} (t : CTm T Γ l P) : LabBot Sg 𝓔 Ax R t :=
  CTm.proof_labBot hS hF hE hE' t

/-- **A label term has every type that cannot be entered**: every domain of the type entails `⊥`.
The regions under its `λ`s are typed by `⊥`, and the stoup by the rule of subtyping at a `⊥`
domain. -/
theorem CDerOnRev.lab_of_isBot {R : CRuleRev → Prop} (hS : ∀ c, c.isGen = true → R c)
    (hF : ∀ c, c.isLabFormer = true → R c) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l} (t : CTm T Γ l (.lab k))
    {M : LTyR T.parts Γ k} (hM : M.IsBot) : CDerOnRev Sg 𝓔 Ax R (.lab μ L t M) :=
  CDerOnRev.proof_lab_of_isBot hS hF hE hE' t hM

section Eta

variable {R : CRuleRev → Prop} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLabRev.arr_eta_aux (hS : ∀ c, c.isGen = true → R c)
    (hF : ∀ c, c.isLabFormer = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenLabRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t M) : ArrEtaRev Sg 𝓔 Ax R μ L t M :=
  GenLabRev.proof_arr_eta_aux hS hF hI hE hE' h

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

/-- **(S7), ⇒-η, from left to right**: `Γ | k : L ⊢ λx. t x : (x : A) ⇒ P ! φ` gives
`Γ | k : L ⊢ t : (x : A) ⇒ P ! φ`, for rules that have those of the formers of label terms. -/
theorem CDerOnRev.arr_eta (hF : ∀ c, c.isLabFormer = true → R c) {A : S.Ty}
    {t : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx}
    (h : CDerOnRev Sg 𝓔 Ax R (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOnRev Sg 𝓔 Ax R (.lab μ L t (.arr A P φ)) :=
  GenLabRev.arr_eta_aux hS hF hI hE hE' (h.gen_lab hS hI hE hE') t rfl

omit hI in
/-- **(S7), ⇒-η, from right to left**: `Γ | k : L ⊢ t : (x : A) ⇒ P ! φ` gives
`Γ | k : L ⊢ λx. t x : (x : A) ⇒ P ! φ`, if an effect has the predicates of `φ` exactly. -/
theorem CDerOnRev.arr_eta_inv (ha : R .app) (hl : R .lam) {A : S.Ty}
    {t : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx} (ε : 𝓔.E (A :: Γ))
    (h₁ : φ.le (𝓔.fx ε)) (h₂ : (𝓔.fx ε).le φ)
    (h : CDerOnRev Sg 𝓔 Ax R (.lab μ L t (.arr A P φ))) :
    CDerOnRev Sg 𝓔 Ax R (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  CDerOnRev.proof_arr_eta_inv hS hE hE' ha hl ε h₁ h₂ h

/-- The rule ⇒-η with the typing of the left side only. -/
theorem CDerOnRev.arrEta_left (hF : ∀ c, c.isLabFormer = true → R c) (hc : R .arrEta) {b : Bool}
    {A : S.Ty} {t : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx}
    (h : CDerOnRev Sg 𝓔 Ax R (.lab .part L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOnRev Sg 𝓔 Ax R (.eqLab b L (.lam (.app t.wk (.var .z))) t (.arr A P φ)) :=
  .arrEta hc h (h.arr_eta hS hI hE hE' hF)

omit hI in
/-- The rule ⇒-η with the typing of the right side only, if an effect has the predicates of the
type exactly. -/
theorem CDerOnRev.arrEta_right (hc : R .arrEta) (ha : R .app) (hl : R .lam) {b : Bool} {A : S.Ty}
    {t : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx} (ε : 𝓔.E (A :: Γ))
    (h₁ : φ.le (𝓔.fx ε)) (h₂ : (𝓔.fx ε).le φ)
    (h : CDerOnRev Sg 𝓔 Ax R (.lab .part L t (.arr A P φ))) :
    CDerOnRev Sg 𝓔 Ax R (.eqLab b L (.lam (.app t.wk (.var .z))) t (.arr A P φ)) :=
  .arrEta hc (h.arr_eta_inv hS hE hE' ha hl ε h₁ h₂) h

end Eta

end Ref

end SSA
