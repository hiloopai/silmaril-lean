module

public import Silmaril.SSA.SignatureTransport.Model.Defs

/-!
# Inverse environment maps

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

theorem env_right : ∀ (Γ : Ctx S) (γ : D.env (h.ctx Γ)),
    EnvDen.toMap h.base D.base Γ (p.env Γ γ) = γ
  | [], _ => rfl
  | X :: Γ, γ => Prod.ext (env_right Γ γ.1) (TyDen.toMap_ofMap h.base D.base X γ.2)

theorem env_left : ∀ (Γ : Ctx S) (γ : p.model.env Γ),
    p.env Γ (EnvDen.toMap h.base D.base Γ γ) = γ
  | [], _ => rfl
  | X :: Γ, γ => Prod.ext (env_left Γ γ.1) (TyDen.ofMap_toMap h.base D.base X γ.2)

include V in
theorem eval (v : Tm S .pure Γ X) (γ : D.env (h.ctx Γ)) :
    TyDen.ofMap h.base D.base X (D.val (v.map h) γ) = p.model.val v (p.env Γ γ) := by
  have hv := D.val_map h B p.flip p.loc v (p.env Γ γ)
  rw [env_right] at hv
  let T : ThrModel p.raw.toInterpretation N :=
    { tidN := ⟨V.tidN.of, V.tidN.nm, V.tidN.of_smul, V.tidN.nm_smul, V.tidN.nm_of⟩
      lckN := ⟨V.lckN.of, V.lckN.nm, V.lckN.of_smul, V.lckN.nm_smul, V.lckN.nm_of⟩
      Fml := V.Fml, nomF := V.nomF, sem := V.sem, sem_smul := V.sem_smul
      lvl := V.lvl, lvl_smul := V.lvl_smul }
  -- Both restatements on parts forget the observation policy.
  exact (congrArg _ hv).trans ((TyDen.ofMap_toMap _ _ _ _).trans
    ((T.val_eq v _).symm.trans ((p.thread V).val_eq v _)))

end Proofs

end SSA.SignatureTransport
