module

public import Silmaril.SSA.LexicalReflection.Substitution.Defs
import Silmaril.Proofs.SSA.LexicalReflection.Substitution

/-! Commutation and composition of substitutions on the original lexical region syntax. -/

public section

namespace SSA.LexicalReflection

open Rgn LexEquations

variable {S : Sig} {Γ Δ Θ K L M N : Ctx S} {A B : S.Ty}

theorem ren_subst (r : Rgn S Γ L) (ρ : Ren Γ Δ) (σ : Subst Δ Θ) :
    (r.ren ρ).subst σ = r.subst (Subst.renL ρ σ) :=
  Proofs.ren_subst r ρ σ

theorem subst_ren (r : Rgn S Γ L) (σ : Subst Γ Δ) (ρ : Ren Δ Θ) :
    (r.subst σ).ren ρ = r.subst (σ.renR ρ) :=
  Proofs.subst_ren r σ ρ

theorem lren_subst (r : Rgn S Γ K) (ρ : Ren K L) (σ : Subst Γ Δ) :
    (r.lren ρ).subst σ = (r.subst σ).lren ρ :=
  Proofs.lren_subst r ρ σ

theorem wk_subst (r : Rgn S (A :: Γ) L) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := B)).lift).subst σ.lift.lift = (r.subst σ.lift).ren Ren.wk.lift :=
  Proofs.wk_subst r σ

theorem lsubst_subst (r : Rgn S Γ K) (f : LSubst S Γ K L) (σ : Subst Γ Δ) :
    (r.lsubst f).subst σ = (r.subst σ).lsubst (values f σ) :=
  Proofs.lsubst_subst r f σ

theorem lsubst_ren (r : Rgn S Γ K) (f : LSubst S Γ K L) (ρ : Ren Γ Δ) :
    (r.lsubst f).ren ρ = (r.ren ρ).lsubst (fun _ x => (f x).ren ρ.lift) :=
  Proofs.lsubst_ren r f ρ

theorem lren_lsubst (r : Rgn S Γ K) (ρ : Ren K L) (f : LSubst S Γ L M) :
    (r.lren ρ).lsubst f = r.lsubst (pre ρ f) :=
  Proofs.lren_lsubst r ρ f

theorem post_wk (f : LSubst S Γ K L) (ρ : Ren L M) :
    post (f.wk (B := A)) ρ = (post f ρ).wk :=
  Proofs.post_wk f ρ

theorem lsubst_lren (r : Rgn S Γ K) (f : LSubst S Γ K L) (ρ : Ren L M) :
    (r.lsubst f).lren ρ = r.lsubst (post f ρ) :=
  Proofs.lsubst_lren r f ρ

theorem lsubst_comp (r : Rgn S Γ K) (f : LSubst S Γ K L) (g : LSubst S Γ L M) :
    (r.lsubst f).lsubst g = r.lsubst (compose f g) :=
  Proofs.lsubst_comp r f g

end SSA.LexicalReflection
