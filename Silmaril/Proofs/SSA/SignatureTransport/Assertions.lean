module

public import Silmaril.Proofs.SSA.SignatureTransport.Env
public import Silmaril.Proofs.SSA.SignatureTransport.Values

/-!
# Assertion connectives and value tests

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

variable {P Q : CAssn (p.thread V) Γ}

theorem entails (hp : P.Entails Q) :
    ((p.annotations V).assn P).Entails ((p.annotations V).assn Q) :=
  fun γ => hp (p.env Γ γ)

theorem exists_value (q : p.model.ty X → Prop) :
    (∃ x, q x) ↔ ∃ x, q (TyDen.ofMap h.base D.base X x) :=
  ⟨fun ⟨x, hx⟩ => ⟨TyDen.toMap _ _ _ x, (TyDen.ofMap_toMap h.base D.base X x).symm ▸ hx⟩, fun ⟨_, hx⟩ => ⟨_, hx⟩⟩

theorem ex (P : CAssn (p.thread V) (X :: Γ)) :
    (p.annotations V).assn P.ex = ((p.annotations V).assn P).ex :=
  Assn.ext fun γ => Set.ext fun w => exists_value p (fun x => w ∈ P.sat (p.env Γ γ, x))

theorem parts_eval (v : Tm S .pure Γ X) (γ : D.env (h.ctx Γ)) :
    TyDen.ofMap h.base D.base X (V.parts.val (v.map h) γ) = (p.thread V).parts.val v (p.env Γ γ) :=
  (congrArg _ (V.val_eq (v.map h) γ)).trans ((eval p V v γ).trans ((p.thread V).val_eq v _).symm)

theorem parts_eq (v : Tm S .pure Γ X) (γ : D.env (h.ctx Γ)) (x : D.ty (h.ty X)) :
    (p.thread V).parts.val v (p.env Γ γ) = TyDen.ofMap h.base D.base X x ↔
      V.parts.val (v.map h) γ = x := by
  rw [← parts_eval p V v γ]
  exact (Function.LeftInverse.injective (TyDen.toMap_ofMap h.base D.base X)).eq_iff

theorem eqTop (v : Tm S .pure Γ X) :
    (p.annotations V).assn (Assn.eqTop v) = Assn.eqTop (v.map h) :=
  Assn.ext fun γ => Set.ext fun _ => eq_comm.trans ((parts_eq p V v γ.1 γ.2).trans eq_comm)

theorem pairTop (v : Tm S .pure Γ (.prod X Y)) :
    (p.annotations V).assn (Assn.pairTop v) = Assn.pairTop (v.map h) :=
  Assn.ext fun γ => Set.ext fun _ => parts_eq p V v γ.1.1 (γ.1.2, γ.2)

theorem inlTop (v : Tm S .pure Γ (.sum X Y)) :
    (p.annotations V).assn (Assn.inlTop v) = Assn.inlTop (v.map h) :=
  Assn.ext fun γ => Set.ext fun _ => parts_eq p V v γ.1 (.inl γ.2)

theorem inrTop (v : Tm S .pure Γ (.sum X Y)) :
    (p.annotations V).assn (Assn.inrTop v) = Assn.inrTop (v.map h) :=
  Assn.ext fun γ => Set.ext fun _ => parts_eq p V v γ.1 (.inr γ.2)

theorem subst (P : CAssn (p.thread V) (X :: Γ)) (v : Tm S .pure Γ X) :
    (p.annotations V).assn (P.subst v) = ((p.annotations V).assn P).subst (v.map h) :=
  Assn.ext fun γ => congrArg (fun x => P.sat (p.env Γ γ, x)) (parts_eval p V v γ).symm

theorem witness (P : Assn p.model.toInterpretation (X :: Γ)) (v : Tm S .pure Γ X) :
    (p.annotations V).assn (liftA (p.thread V) (P.subst v)) =
      liftA V (((p.annotations V).plain P).subst (v.map h)) :=
  Assn.ext fun γ => congrArg (fun x => liftS (P.sat (p.env Γ γ, x))) (eval p V v γ).symm

end Proofs

end SSA.SignatureTransport
