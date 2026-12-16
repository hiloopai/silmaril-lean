module

public import Silmaril.Proofs.SSA.SignatureTransport.Labels

/-!
# Renaming under all marked binders

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open SSA.Ref (TyDen EnvDen)
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

namespace Proofs

include V in
theorem renEnv {ρ : Ren Γ Δ} {σ : Ren (h.ctx Γ) (h.ctx Δ)}
    (k : Ren.Over h ρ σ) (γ : D.env (h.ctx Δ)) :
    p.env Γ (D.renEnv σ γ) = p.model.renEnv ρ (p.env Δ γ) := by
  induction Γ with
  | nil => rfl
  | cons X Γ ih =>
    refine Prod.ext (ih (ρ := fun _ x => ρ (.s x)) (σ := fun _ x => σ (.s x))
      (fun _ x => k (.s x))) ?_
    refine (congrArg (fun y => TyDen.ofMap h.base D.base X (D.var y γ)) (k .z)).trans ?_
    simpa only [Interpretation.val, Tm.map, Interpretation.renEnv] using eval p V (.var (ρ .z)) γ

theorem plain_ren {ρ : Ren Γ Δ} {σ : Ren (h.ctx Γ) (h.ctx Δ)}
    (k : Ren.Over h ρ σ) (P : Assn p.model.toInterpretation Γ) :
    (p.annotations V).plain (P.ren ρ) = ((p.annotations V).plain P).ren σ :=
  Assn.ext fun γ => congrArg P.sat (renEnv p V k γ).symm

theorem formula_ren {ρ : Ren Γ Δ} {σ : Ren (h.ctx Γ) (h.ctx Δ)}
    (k : Ren.Over h ρ σ) (P : FmlIn (p.thread V) Γ) :
    (p.annotations V).formula (P.ren ρ) = ((p.annotations V).formula P).ren σ := by
  exact FmlIn.ext' (fun γ => congrArg P.at (renEnv p V k γ).symm) rfl

variable {ξ : Comp Γ} {ζ : Comp Δ} {q : S.CTy}

structure RenBetween (h : S.Hom U) (ρ : MRen ξ ζ) (σ : MRen (marks h ξ) (marks h ζ)) : Prop where
  all : Ren.Over h ρ.all σ.all
  val : RenAt (marks_ctx h ξ) (marks_ctx h ζ) ρ.val σ.val

namespace RenBetween

variable {ρ : MRen ξ ζ} {σ : MRen (marks h ξ) (marks h ζ)}

theorem liftC (k : RenBetween h ρ σ) : RenBetween h (ρ.liftC (A := X)) σ.liftC :=
  ⟨k.all.lift, k.val.lift⟩

theorem liftG (k : RenBetween h ρ σ) : RenBetween h (ρ.liftG (A := X)) σ.liftG :=
  ⟨k.all.lift, k.val⟩

theorem wkC : RenBetween h (MRen.wkC (c := ξ) (A := X)) MRen.wkC :=
  ⟨.wk, RenAt.wk _⟩

theorem wkG : RenBetween h (MRen.wkG (c := ξ) (A := X)) MRen.wkG :=
  ⟨.wk, RenAt.id _⟩

theorem applyVal (k : RenBetween h ρ σ) (v : Tm S .pure ξ.ctx X) :
    value h ζ (v.ren ρ.val) = (value h ξ v).ren σ.val :=
  k.val.value v

end RenBetween

private theorem body_ren {Z Z' : U.Ty} {Γ' Δ' : Ctx U} {ξ' : Comp Γ'} {ζ' : Comp Δ'} {l' : U.LTy}
    (e : Z = Z') (t : CTm V (Z :: Γ') ξ'.c l' .reg) (σ : MRen ξ' ζ') :
    castBody e (t.ren σ.liftC) = (castBody e t).ren σ.liftC := by cases e; rfl

private theorem castTy_ren {Z Z' : U.Ty} {Γ' Δ' : Ctx U}
    (e : Z = Z') (v : Tm U .pure Γ' Z) (σ : Ren Γ' Δ') :
    Tm.castTy e (v.ren σ) = (Tm.castTy e v).ren σ := by cases e; rfl

theorem term_ren (t : CTm (p.thread V) Γ ξ l q)
    {ρ : MRen ξ ζ} {σ : MRen (marks h ξ) (marks h ζ)} (k : RenBetween h ρ σ) :
    (p.annotations V).term (t.ren ρ) = ((p.annotations V).term t).ren σ := by
  induction t generalizing Δ ζ <;> simp only [Annotations.term, CTm.ren]
  case op f v r ih =>
    rw [k.applyVal, ih k.liftC, body_ren, castTy_ren]
  all_goals congr 1 <;> first
    | exact k.applyVal _
    | exact plain_ren p V k.all.lift _
    | exact formula_ren p V k.all _
    | apply_rules [RenBetween.liftC, RenBetween.liftG]

end Proofs

end SSA.SignatureTransport
