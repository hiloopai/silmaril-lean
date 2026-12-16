module

public import Silmaril.Proofs.SSA.SignatureTransport.Renaming

/-!
# Stoup substitution, purity and locality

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

namespace Proofs

variable {ξ : Comp Γ} {q : S.CTy}

theorem term_wk (t : CTm (p.thread V) Γ ξ l q) :
    (p.annotations V).term (t.wk (A := X)) = ((p.annotations V).term t).wk :=
  term_ren p V t .wkC

theorem term_wkG (t : CTm (p.thread V) Γ ξ l q) :
    (p.annotations V).term (t.wkG (A := X)) = ((p.annotations V).term t).wkG :=
  term_ren p V t .wkG

theorem term_lift (t : CTm (p.thread V) (X :: Γ) ξ.c l q) :
    (p.annotations V).term (t.ren (MRen.wkC (A := Y)).liftC) =
      ((p.annotations V).term t).ren MRen.wkC.liftC :=
  term_ren p V t RenBetween.wkC.liftC

private theorem swapVal {Γ' : Ctx U} (e : h.ctx Γ = Γ') :
    RenAt (Γ := Y :: X :: Γ) (Δ := X :: Y :: Γ)
      (congrArg (fun g => h.ty Y :: h.ty X :: g) e)
      (congrArg (fun g => h.ty X :: h.ty Y :: g) e) Ren.swap Ren.swap := by
  cases e; exact Ren.Over.swap

theorem term_swap (t : CTm (p.thread V) (Y :: X :: Γ) ξ.c.c l q) :
    (p.annotations V).term (t.ren MRen.swap9BA) = ((p.annotations V).term t).ren MRen.swap9BA :=
  term_ren p V t ⟨.swap, swapVal (marks_ctx h ξ)⟩

private theorem body_ssubst {Z Z' : U.Ty} {Γ' : Ctx U} {ξ' : Comp Γ'} {l' m : U.LTy}
    (e : Z = Z') (t : CTm V (Z :: Γ') ξ'.c l' .reg) (θ : CTm V Γ' ξ' m (.lab l')) :
    castBody e (t.ssubst θ.wk) = (castBody e t).ssubst θ.wk := by cases e; rfl

theorem term_ssubst {k : S.LTy} (t : CTm (p.thread V) Γ ξ l q)
    (θ : CTm (p.thread V) Γ ξ k (.lab l)) :
    (p.annotations V).term (t.ssubst θ) =
      ((p.annotations V).term t).ssubst ((p.annotations V).term θ) := by
  induction t <;>
    simp only [CTm.ssubst, Annotations.term, *, term_wk, term_wkG, body_ssubst]

theorem pure {t : CTm (p.thread V) Γ ξ l q} (ht : t.Pure) : ((p.annotations V).term t).Pure := by
  induction ht <;> rule_by_tag SSA.Designated.Ref.CTm.Pure <;> assumption

private theorem body_local {Z Z' : U.Ty} {Γ' : Ctx U} {ξ' : Comp Γ'} {l' : U.LTy}
    (e : Z = Z') (t : CTm V (Z :: Γ') ξ'.c l' .reg) : (castBody e t).Local = t.Local := by
  cases e; rfl

theorem term_local (t : CTm (p.thread V) Γ ξ l q) : ((p.annotations V).term t).Local = t.Local := by
  induction t <;> simp only [Annotations.term, CTm.Local, body_local, *]

end Proofs

end SSA.SignatureTransport
