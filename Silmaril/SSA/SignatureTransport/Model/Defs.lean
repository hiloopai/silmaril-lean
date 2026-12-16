module

public import Silmaril.SSA.SignatureTransport.Syntax.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Restrict.Thms

/-!
# Restriction with observation permission

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open SSA.Ref (TyDen EnvDen)
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}

/-- The designated base type and action needed by model restriction. -/
structure Restriction (h : S.Hom U) (D : Model A B' W) (B : S.BaseDes) : Prop where
  flip : h.eop B.flip.op = D.flip.op
  loc : h.base B.loc = D.loc

namespace Restriction

variable (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))

/-- The frozen restriction defaults to permitting every observation. -/
abbrev raw := D.restrict h B p.flip p.loc

/-- Present a family on a source sort as a family on its image. -/
def family (X : S.Ty) (P : Fam A (p.raw.ty X) W) : Fam A (D.ty (h.ty X)) W where
  sat x := P.sat (TyDen.ofMap h.base D.base X x)
  fs := by
    obtain ⟨s, hs⟩ := P.fs
    exact ⟨s, fun π hp x => (hs π hp _).trans (congrArg P.sat (TyDen.ofMap_smul _ _ π X x)).symm⟩

/-- Keep the machine and values of the frozen restriction, pulling back
the observation policy as well (decision 68). -/
abbrev model : Model A B W :=
  { p.raw with Observable := fun X P => D.Observable (h.ty X) (p.family X P) }

/-- The thread layer uses the same closed formulas, levels and resource parts. -/
@[reducible]
def thread : ThrModel p.model.toInterpretation N where
  tidN := ⟨V.tidN.of, V.tidN.nm, V.tidN.of_smul, V.tidN.nm_smul, V.tidN.nm_of⟩
  lckN := ⟨V.lckN.of, V.lckN.nm, V.lckN.of_smul, V.lckN.nm_smul, V.lckN.nm_of⟩
  Fml := V.Fml
  nomF := V.nomF
  sem := V.sem
  sem_smul := V.sem_smul
  lvl := V.lvl
  lvl_smul := V.lvl_smul

/-- Read a target assignment as an assignment in the restricted model. -/
def env : (Γ : Ctx S) → D.env (h.ctx Γ) → p.model.env Γ
  | [], γ => γ
  | X :: Γ, γ => (env Γ γ.1, TyDen.ofMap h.base D.base X γ.2)

theorem env_smul (π : FinPerm A) : ∀ (Γ : Ctx S) (γ : D.env (h.ctx Γ)),
    p.env Γ (π • γ) = π • p.env Γ γ
  | [], _ => rfl
  | X :: Γ, γ => Prod.ext (env_smul π Γ γ.1) (TyDen.ofMap_smul h.base D.base π X γ.2)

/-- Reindex all three annotations along the same equivariant map. -/
def annotations : Annotations h (p.thread V) V where
  plain P := ⟨fun γ => P.sat (p.env _ γ), fun π γ w hw => by
    rw [p.env_smul]; exact P.smul_mem π _ w hw⟩
  assn P := ⟨fun γ => P.sat (p.env _ γ), fun π γ w hw => by
    rw [p.env_smul]; exact P.smul_mem π _ w hw⟩
  formula P := ⟨fun γ => P.at (p.env _ γ), fun π γ => by
    rw [p.env_smul]; exact P.at_smul π _, P.lv, fun γ => P.lvl_at (p.env _ γ)⟩

end Restriction

end SSA.SignatureTransport
