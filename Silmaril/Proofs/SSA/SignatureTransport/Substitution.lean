module

public import Silmaril.Proofs.SSA.SignatureTransport.Renaming

/-!
# Substitution under all marked binders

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

section

variable {Γ' Δ' : Ctx U}

@[expose] def SubstAt (e : h.ctx Γ = Γ') (f : h.ctx Δ = Δ') (ρ : Subst Γ Δ) (σ : Subst Γ' Δ') : Prop :=
  Subst.Over h ρ (e.symm ▸ f.symm ▸ σ)

namespace SubstAt

variable {e : h.ctx Γ = Γ'} {f : h.ctx Δ = Δ'} {ρ : Subst Γ Δ} {σ : Subst Γ' Δ'}

theorem lift (k : SubstAt e f ρ σ) :
    SubstAt (h := h) (Γ := X :: Γ) (Δ := X :: Δ) (congrArg (List.cons _) e)
      (congrArg (List.cons _) f) ρ.lift σ.lift := by
  cases e; cases f; exact Subst.Over.lift k

theorem id (e : h.ctx Γ = Γ') : SubstAt e e (Subst.id Γ) (Subst.id Γ') := by
  cases e; exact Subst.Over.id

theorem wk (e : h.ctx Γ = Γ') :
    SubstAt (Δ := X :: Γ) e (congrArg (List.cons _) e) Subst.wk Subst.wk := by
  cases e; exact Subst.Over.wk

theorem value (k : SubstAt e f ρ σ) (v : Tm S .pure Γ X) :
    (f ▸ (v.subst ρ).map h) = (e ▸ v.map h : Tm U .pure Γ' (h.ty X)).subst σ := by
  cases e; cases f; exact Tm.map_subst h v k

theorem cons (k : SubstAt e f ρ σ) (v : Tm S .pure Δ X) :
    SubstAt (Γ := X :: Γ) (congrArg (List.cons _) e) f (ρ.cons v)
      (σ.cons (f ▸ v.map h)) := by
  cases e; cases f; exact Subst.Over.cons k v

theorem pair (e : h.ctx Γ = Γ') :
    SubstAt (Γ := .prod X Y :: Γ) (Δ := Y :: X :: Γ)
      (congrArg (List.cons _) e) (congrArg (fun g => h.ty Y :: h.ty X :: g) e)
      Subst.pair Subst.pair := by
  cases e; exact Subst.Over.pair

end SubstAt

end

include V in
theorem substEnv {ρ : Subst Γ Δ} {σ : Subst (h.ctx Γ) (h.ctx Δ)}
    (k : Subst.Over h ρ σ) (γ : D.env (h.ctx Δ)) :
    p.env Γ (D.substEnv σ γ) = p.model.substEnv ρ (p.env Δ γ) := by
  induction Γ with
  | nil => rfl
  | cons X Γ ih =>
    refine Prod.ext (ih (ρ := fun _ x => ρ (.s x)) (σ := fun _ x => σ (.s x))
      (fun _ x => k (.s x))) ?_
    exact (congrArg (fun v => TyDen.ofMap h.base D.base X (D.val v γ)) (k .z)).trans
      (eval p V (ρ .z) γ)

theorem plain_subst {ρ : Subst Γ Δ} {σ : Subst (h.ctx Γ) (h.ctx Δ)}
    (k : Subst.Over h ρ σ) (P : Assn p.model.toInterpretation Γ) :
    (p.annotations V).plain (P.substS ρ) = ((p.annotations V).plain P).substS σ :=
  Assn.ext fun γ => congrArg P.sat (substEnv p V k γ).symm

theorem formula_subst {ρ : Subst Γ Δ} {σ : Subst (h.ctx Γ) (h.ctx Δ)}
    (k : Subst.Over h ρ σ) (P : FmlIn (p.thread V) Γ) :
    (p.annotations V).formula (P.subst ρ) = ((p.annotations V).formula P).subst σ := by
  exact FmlIn.ext' (fun γ => congrArg P.at (substEnv p V k γ).symm) rfl

variable {ξ : Comp Γ} {ζ : Comp Δ} {q : S.CTy}

structure SubstBetween (h : S.Hom U) (ρ : MSubst ξ ζ) (σ : MSubst (marks h ξ) (marks h ζ)) : Prop where
  all : Subst.Over h ρ.all σ.all
  val : SubstAt (marks_ctx h ξ) (marks_ctx h ζ) ρ.val σ.val

namespace SubstBetween

variable {ρ : MSubst ξ ζ} {σ : MSubst (marks h ξ) (marks h ζ)}

theorem liftC (k : SubstBetween h ρ σ) : SubstBetween h (ρ.liftC (A := X)) σ.liftC :=
  ⟨k.all.lift, k.val.lift⟩

theorem liftG (k : SubstBetween h ρ σ) : SubstBetween h (ρ.liftG (A := X)) σ.liftG :=
  ⟨k.all.lift, k.val⟩

theorem id : SubstBetween h (MSubst.id ξ) (MSubst.id (marks h ξ)) :=
  ⟨.id, SubstAt.id _⟩

theorem wkC : SubstBetween h (MSubst.wkC9BA (c := ξ) (A := X)) MSubst.wkC9BA :=
  ⟨.wk, SubstAt.wk _⟩

theorem consC (k : SubstBetween h ρ σ) (v : Tm S .pure ζ.ctx X) :
    SubstBetween h (ρ.consC v) (σ.consC (value h ζ v)) := by
  refine ⟨?_, k.val.cons v⟩
  change Subst.Over h (ρ.all.cons v.lg) (σ.all.cons (value h ζ v).lg)
  rw [← value_lg]
  exact k.all.cons v.lg

theorem consG (k : SubstBetween h ρ σ) (v : Tm S .pure Δ X) :
    SubstBetween h (ρ.consG v) (σ.consG (v.map h)) :=
  ⟨k.all.cons v, k.val⟩

theorem pair : SubstBetween h (MSubst.pair (c := ξ) (A := X) (B := Y)) MSubst.pair :=
  ⟨.pair, SubstAt.pair (marks_ctx h ξ)⟩

theorem applyVal (k : SubstBetween h ρ σ) (v : Tm S .pure ξ.ctx X) :
    value h ζ (v.subst ρ.val) = (value h ξ v).subst σ.val :=
  k.val.value v

end SubstBetween

private theorem body_subst {Z Z' : U.Ty} {Γ' Δ' : Ctx U} {ξ' : Comp Γ'} {ζ' : Comp Δ'} {l' : U.LTy}
    (e : Z = Z') (t : CTm V (Z :: Γ') ξ'.c l' .reg) (σ : MSubst ξ' ζ') :
    castBody e (t.subst σ.liftC) = (castBody e t).subst σ.liftC := by cases e; rfl

private theorem castTy_subst {Z Z' : U.Ty} {Γ' Δ' : Ctx U}
    (e : Z = Z') (v : Tm U .pure Γ' Z) (σ : Subst Γ' Δ') :
    Tm.castTy e (v.subst σ) = (Tm.castTy e v).subst σ := by cases e; rfl

theorem term_subst (t : CTm (p.thread V) Γ ξ l q)
    {ρ : MSubst ξ ζ} {σ : MSubst (marks h ξ) (marks h ζ)} (k : SubstBetween h ρ σ) :
    (p.annotations V).term (t.subst ρ) = ((p.annotations V).term t).subst σ := by
  induction t generalizing Δ ζ <;> simp only [Annotations.term, CTm.subst]
  case op f v r ih =>
    rw [k.applyVal, ih k.liftC, body_subst, castTy_subst]
  all_goals congr 1 <;> first
    | exact k.applyVal _
    | exact plain_subst p V k.all.lift _
    | exact formula_subst p V k.all _
    | apply_rules [SubstBetween.liftC, SubstBetween.liftG]

end Proofs

end SSA.SignatureTransport
