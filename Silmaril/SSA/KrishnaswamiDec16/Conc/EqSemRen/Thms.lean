module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSemRen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSem.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Axiom.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqSemRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSemRen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ Δ : Ctx S}

/-- A renaming denotes the same map of environments in the two models. -/
theorem ThrModelD16.renEnv_eq (T : ThrModelD16 I) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    T.parts.renEnv ρ δ = I.renEnv ρ δ :=
  ThrModelD16.proof_renEnv_eq T ρ δ

/-- The names of a renamed environment are names of the environment. -/
theorem ModelD16.supp_renEnv (ρ : Ren Γ Δ) (δ : I.env Δ) :
    supp (𝔸 := 𝔸) (I.renEnv ρ δ) ⊆ supp δ :=
  ModelD16.proof_supp_renEnv ρ δ

/-- The postcondition of a renamed label type. -/
theorem postD_renD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (ρ : Ren Γ Δ) (δ : I.env Δ) (o : Obs) :
    postDD16 (L.ren ρ) δ o = postDD16 L (I.renEnv ρ δ) o :=
  proof_postD_renD16 L ρ δ o

/-- **The semantic equality of regions is kept by renaming.** -/
theorem CEqRegD16.ren {E : EqSemD16 T} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} (h : CEqRegD16 E L r r' P) (ρ : Ren Γ Δ) :
    CEqRegD16 E (L.ren ρ) (r.ren ρ) (r'.ren ρ) (P.ren ρ) :=
  CEqRegD16.proof_ren h ρ

end Ref

end SSA
