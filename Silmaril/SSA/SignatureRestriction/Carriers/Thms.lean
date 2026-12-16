module

public import Silmaril.SSA.SignatureRestriction.Carriers.Defs
import Silmaril.Proofs.SSA.SignatureRestriction.Carriers

/-! Equality includes the nominal actions and finite supports. -/

public section

namespace SSA.SignatureRestriction

open Nom Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [NomSepAlg 𝔸 W]

variable {s t : Sig} (h : Sig.Hom s t) (b : t.Base → Type) [∀ k, Nominal 𝔸 (b k)]

theorem tyEq (A : s.Ty) :
    tyObj (𝔸 := 𝔸) (rebase h.base b) A = tyObj b (h.ty A) :=
  Proofs.tyEq h b A

theorem envEq (Γ : Ctx s) :
    envObj (𝔸 := 𝔸) (rebase h.base b) Γ = envObj b (h.ctx Γ) :=
  Proofs.envEq h b Γ

theorem labEq (L : s.LTy) :
    tyObj (𝔸 := 𝔸) (rebase h.base b) L.erase = tyObj b (h.lty L).erase :=
  Proofs.labEq h b L

theorem tyElem (A : s.Ty) (a : TyDen (rebase h.base b) A) :
    elem (tyEq (𝔸 := 𝔸) h b A) a = TyDen.toMap h.base b A a :=
  Proofs.tyElem h b A a

theorem envElem (Γ : Ctx s) (γ : EnvDen (rebase h.base b) Γ) :
    elem (envEq (𝔸 := 𝔸) h b Γ) γ = EnvDen.toMap h.base b Γ γ :=
  Proofs.envElem h b Γ γ

end SSA.SignatureRestriction
