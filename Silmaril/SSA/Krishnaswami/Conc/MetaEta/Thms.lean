module

public import Silmaril.SSA.Krishnaswami.Conc.MetaEta.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaEta

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEta.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

section Eta

variable {R : CRule → Prop} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.arr_eta_aux (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : ArrEta Sg 𝓔 Ax R μ L t M :=
  GenLab.proof_arr_eta_aux hS hI hE hE' h

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

/-- **(S7), ⇒-η, from left to right**: `Γ | k : L ⊢ λx. t x : (x : A) ⇒ P ! φ` gives `P ⊢ ⊥` or
`Γ | k : L ⊢ t : (x : A) ⇒ P ! φ`. -/
theorem CDerOn.arr_eta {A : S.Ty} {t : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    P.Entails .bot ∨ CDerOn Sg 𝓔 Ax R (.lab μ L t (.arr A P φ)) :=
  GenLab.arr_eta_aux hS hI hE hE' (h.gen_lab hS hI hE hE') t rfl

omit hI in
/-- **(S7), ⇒-η, from right to left**: `Γ | k : L ⊢ t : (x : A) ⇒ P ! φ` gives
`Γ | k : L ⊢ λx. t x : (x : A) ⇒ P ! φ`, if an effect has the predicates of `φ` exactly. -/
theorem CDerOn.arr_eta_inv (ha : R .app) (hl : R .lam) {A : S.Ty}
    {t : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx} (ε : 𝓔.E (A :: Γ))
    (h₁ : φ.le (𝓔.fx ε)) (h₂ : (𝓔.fx ε).le φ)
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t (.arr A P φ))) :
    CDerOn Sg 𝓔 Ax R (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  CDerOn.proof_arr_eta_inv hS hE hE' ha hl ε h₁ h₂ h

/-- The rule ⇒-η with the typing of the left side only, at a type that does not entail `⊥`. -/
theorem CDerOn.arrEta_left (hc : R .arrEta) {b : Bool} {A : S.Ty}
    {t : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx} (hP : ¬ P.Entails .bot)
    (h : CDerOn Sg 𝓔 Ax R (.lab .part L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOn Sg 𝓔 Ax R (.eqLab b L (.lam (.app t.wk (.var .z))) t (.arr A P φ)) :=
  .arrEta hc h ((h.arr_eta hS hI hE hE').resolve_left hP)

omit hI in
/-- The rule ⇒-η with the typing of the right side only, if an effect has the predicates of the
type exactly. -/
theorem CDerOn.arrEta_right (hc : R .arrEta) (ha : R .app) (hl : R .lam) {b : Bool} {A : S.Ty}
    {t : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)} {φ : Fx} (ε : 𝓔.E (A :: Γ))
    (h₁ : φ.le (𝓔.fx ε)) (h₂ : (𝓔.fx ε).le φ)
    (h : CDerOn Sg 𝓔 Ax R (.lab .part L t (.arr A P φ))) :
    CDerOn Sg 𝓔 Ax R (.eqLab b L (.lam (.app t.wk (.var .z))) t (.arr A P φ)) :=
  .arrEta hc (h.arr_eta_inv hS hE hE' ha hl ε h₁ h₂) h

end Eta

end Ref

end SSA
