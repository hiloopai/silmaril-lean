module

public import Silmaril.SSA.ImplementationMaps.Syntax.Defs

import Silmaril.Proofs.SSA.ImplementationMaps.Syntax

/-! Binder proofs for the implementation translation of Krishnaswami's refined terms. -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ Θ : Ctx S} {l k : S.LTy} {p : S.CTy} {A B : S.Ty}

theorem assn_ext {P Q : Assn I Γ} (h : ∀ γ, P.sat γ = Q.sat γ) : P = Q :=
  Proofs.assn_ext h

theorem subst_comp (t : RTm I Γ l p) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (t.subst σ).subst τ = t.subst (σ.comp τ) :=
  Proofs.subst_comp t σ τ

theorem subst_renR (t : RTm I Γ l p) (σ : Subst Γ Δ) (ρ : Ren Δ Θ) :
    (t.subst σ).ren ρ = t.subst (σ.renR ρ) :=
  Proofs.subst_renR t σ ρ

theorem argument_comp (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (argument v).comp σ = argument (v.subst σ) :=
  Proofs.argument_comp v σ

theorem argument_renR (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    (argument v).renR ρ = argument (v.ren ρ) :=
  Proofs.argument_renR v ρ

variable (F : Syntax I)

theorem sub_lift (σ : Subst Γ Δ) : F.sub (σ.lift (A := A)) = (F.sub σ).lift :=
  Proofs.sub_lift F σ

theorem term_ren (t : RTm I Γ l p) (ρ : Ren Γ Δ) :
    F.term (t.ren ρ) = (F.term t).ren ρ :=
  Proofs.term_ren F t ρ

theorem term_subst (t : RTm I Γ l p) (σ : Subst Γ Δ) :
    F.term (t.subst σ) = (F.term t).subst (F.sub σ) :=
  Proofs.term_subst F t σ

theorem term_ssubst (t : RTm I Γ l p) (θ : RTm I Γ k (.lab l)) :
    F.term (t.ssubst θ) = (F.term t).ssubst (F.term θ) :=
  Proofs.term_ssubst F t θ

end SSA.Ref.ImplementationMaps
