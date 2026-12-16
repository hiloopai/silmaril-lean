module

public import Silmaril.SSA.SignatureTransport.Fields.Thms
import Silmaril.Proofs.SSA.SignatureTransport.Assertions

/-!
# Substitution and evaluation in the restricted algebra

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

variable {Θ : Ctx S}

/-- A substitution on a mapped context is determined at images of variables,
even when the base sort map is many-to-one. -/
theorem unique {σ : Subst Γ Δ} {t u : Subst (h.ctx Γ) (h.ctx Δ)}
    (ht : Subst.Over h σ t) (hu : Subst.Over h σ u) : t = u := by
  induction Γ with
  | nil => funext X x; exact nomatch x
  | cons X Γ ih =>
    have tail := ih (σ := fun _ x => σ (.s x)) (t := fun _ x => t (.s x))
      (u := fun _ x => u (.s x)) (fun _ x => ht (.s x)) (fun _ x => hu (.s x))
    funext Y x
    cases x with
    | z => exact (ht .z).trans (hu .z).symm
    | s x => exact congrFun (congrFun tail _) x

theorem subst_id : (Subst.id Γ).map h = Subst.id (h.ctx Γ) :=
  unique (Subst.map_over h _) .id

theorem subst_wk : (Subst.ofRen (Ren.wk (Γ := Γ) (A := X))).map h = Subst.ofRen Ren.wk :=
  unique (Subst.map_over h _) .wk

theorem subst_comp (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (σ.comp τ).map h = (σ.map h).comp (τ.map h) := by
  apply unique (Subst.map_over h _)
  intro X x
  change ((σ.map h) (x.map h)).subst (τ.map h) = ((σ x).subst τ).map h
  rw [Subst.map_over h σ x, Tm.map_subst h (σ x) (Subst.map_over h τ)]

theorem parts_substEnv {ρ : Subst Γ Δ} {σ : Subst (h.ctx Γ) (h.ctx Δ)}
    (k : Subst.Over h ρ σ) (γ : D.env (h.ctx Δ)) :
    p.env Γ (V.parts.substEnv σ γ) = (p.thread V).parts.substEnv ρ (p.env Δ γ) := by
  induction Γ with
  | nil => rfl
  | cons X Γ ih =>
    refine Prod.ext (ih (ρ := fun _ x => ρ (.s x)) (σ := fun _ x => σ (.s x))
      (fun _ x => k (.s x))) ?_
    exact (congrArg (fun v => TyDen.ofMap h.base D.base X (V.parts.val v γ)) (k .z)).trans
      (parts_eval p V (ρ .z) γ)

theorem assn_substS (P : CAssn (p.thread V) Γ) (σ : Subst Γ Δ) :
    (p.annotations V).assn (P.substS σ) = ((p.annotations V).assn P).substS (σ.map h) :=
  Assn.ext fun γ => congrArg P.sat (parts_substEnv p V (Subst.map_over h σ) γ).symm

theorem val_eq {P : CAssn (p.thread V) Γ} {v w : Tm S .pure Γ X}
    (ok : ∀ γ, (P.sat γ).Nonempty → p.model.val v γ = p.model.val w γ) :
    ∀ γ, (((p.annotations V).assn P).sat γ).Nonempty → D.val (v.map h) γ = D.val (w.map h) γ :=
  fun γ hx => Function.LeftInverse.injective (TyDen.toMap_ofMap h.base D.base X)
    ((p.eval V v γ).trans ((ok _ hx).trans (p.eval V w γ).symm))

theorem cast_eq_val {X Y : U.Ty} {Ξ : Ctx U} {v w : Tm U .pure Ξ X} {γ : D.env Ξ}
    (e : X = Y) (ok : D.val v γ = D.val w γ) : D.val (Tm.castTy e v) γ = D.val (Tm.castTy e w) γ := by
  cases e; exact ok

private theorem cast_subst {X Y : U.Ty} {Ξ Ψ : Ctx U} (e : X = Y) (v : Tm U .pure Ξ X)
    (σ : Subst Ξ Ψ) : (Tm.castTy e v).subst σ = Tm.castTy e (v.subst σ) := by cases e; rfl

theorem arg_subst (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (σ : Subst Γ Δ) :
    (argument h f v).subst (σ.map h) = argument h f (v.subst σ) := by
  unfold argument
  rw [cast_subst, Tm.map_subst h v (Subst.map_over h σ)]

end Proofs
end SSA.SignatureTransport
