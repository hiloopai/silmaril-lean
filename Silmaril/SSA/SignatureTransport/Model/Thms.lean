module

public import Silmaril.SSA.SignatureTransport.Model.Defs
import Silmaril.Proofs.SSA.SignatureTransport.Labels

/-!
# Values and assertions in the restricted model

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

namespace Restriction

/-- The environment map is inverse to the original value renaming. -/
theorem env_right (γ : D.env (h.ctx Γ)) :
    EnvDen.toMap h.base D.base Γ (p.env Γ γ) = γ :=
  Proofs.env_right p Γ γ

theorem env_left (γ : p.model.env Γ) :
    p.env Γ (EnvDen.toMap h.base D.base Γ γ) = γ :=
  Proofs.env_left p Γ γ

include V in
/-- Reuse value transport with the restricted observation policy. -/
theorem eval (v : Tm S .pure Γ X) (γ : D.env (h.ctx Γ)) :
    TyDen.ofMap h.base D.base X (D.val (v.map h) γ) = p.model.val v (p.env Γ γ) :=
  Proofs.eval p V v γ

theorem entails {P Q : CAssn (p.thread V) Γ} (hp : P.Entails Q) :
    ((p.annotations V).assn P).Entails ((p.annotations V).assn Q) :=
  Proofs.entails p V hp

theorem sub {L M : LTyR (p.thread V).parts Γ l} (hp : SubD L M) :
    SubD ((p.annotations V).label L) ((p.annotations V).label M) :=
  Proofs.sub p V hp

theorem label_wk (L : LTyR (p.thread V).parts Γ l) :
    (p.annotations V).label (L.wk (A := X)) = ((p.annotations V).label L).wk (A := h.ty X) :=
  Proofs.label_wk p V L

end Restriction

/-- Renaming a computational value agrees with renaming its logical inclusion. -/
theorem value_lg (ξ : Comp Γ) (v : Tm S .pure ξ.ctx X) :
    v.lg.map h = (value h ξ v).lg :=
  Proofs.value_lg ξ v

end SSA.SignatureTransport
