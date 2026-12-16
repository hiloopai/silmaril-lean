module

public import Silmaril.SSA.SignatureTransport.Model.Thms
import Silmaril.Proofs.SSA.SignatureTransport.Substitution
import Silmaril.Proofs.SSA.SignatureTransport.Stoup

/-!
# Renaming and substitution of annotated terms

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

namespace Restriction

variable {ξ : Comp Γ} {ζ : Comp Δ} {q : S.CTy}

/-- Both squares matter: annotations see all variables, values only computational ones. -/
theorem term_ren (t : CTm (p.thread V) Γ ξ l q) {ρ : MRen ξ ζ}
    {σ : MRen (marks h ξ) (marks h ζ)} (k : Ren.Over h ρ.all σ.all)
    (kv : Ren.Over h ρ.val ((marks_ctx h ξ).symm ▸ (marks_ctx h ζ).symm ▸ σ.val)) :
    (p.annotations V).term (t.ren ρ) = ((p.annotations V).term t).ren σ :=
  Proofs.term_ren p V t ⟨k, kv⟩

theorem term_subst (t : CTm (p.thread V) Γ ξ l q) {ρ : MSubst ξ ζ}
    {σ : MSubst (marks h ξ) (marks h ζ)} (k : Subst.Over h ρ.all σ.all)
    (kv : Subst.Over h ρ.val ((marks_ctx h ξ).symm ▸ (marks_ctx h ζ).symm ▸ σ.val)) :
    (p.annotations V).term (t.subst ρ) = ((p.annotations V).term t).subst σ :=
  Proofs.term_subst p V t ⟨k, kv⟩

theorem term_wk (t : CTm (p.thread V) Γ ξ l q) :
    (p.annotations V).term (t.wk (A := X)) = ((p.annotations V).term t).wk :=
  Proofs.term_wk p V t

theorem term_wkG (t : CTm (p.thread V) Γ ξ l q) :
    (p.annotations V).term (t.wkG (A := X)) = ((p.annotations V).term t).wkG :=
  Proofs.term_wkG p V t

theorem term_subst₁ (t : CTm (p.thread V) (X :: Γ) ξ.c l q) (v : Tm S .pure ξ.ctx X) :
    (p.annotations V).term (t.subst₁ v) = ((p.annotations V).term t).subst₁ (value h ξ v) :=
  Proofs.term_subst p V t (Proofs.SubstBetween.id.consC v)

theorem term_gsubst₁ (t : CTm (p.thread V) (X :: Γ) ξ.g l q) (v : Tm S .pure Γ X) :
    (p.annotations V).term (t.gsubst₁ v) = ((p.annotations V).term t).gsubst₁ (v.map h) :=
  Proofs.term_subst p V t (Proofs.SubstBetween.id.consG v)

theorem term_ssubst {k : S.LTy} (t : CTm (p.thread V) Γ ξ l q)
    (θ : CTm (p.thread V) Γ ξ k (.lab l)) :
    (p.annotations V).term (t.ssubst θ) =
      ((p.annotations V).term t).ssubst ((p.annotations V).term θ) :=
  Proofs.term_ssubst p V t θ

theorem term_pure {t : CTm (p.thread V) Γ ξ l q} (k : t.Pure) :
    ((p.annotations V).term t).Pure :=
  Proofs.pure p V k

theorem term_local (t : CTm (p.thread V) Γ ξ l q) :
    ((p.annotations V).term t).Local ↔ t.Local :=
  iff_of_eq (Proofs.term_local p V t)

end Restriction

end SSA.SignatureTransport
