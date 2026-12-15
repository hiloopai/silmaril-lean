module

public import Silmaril.SSA.Krishnaswami.Conc.EqSem.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaAssn.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Axiom.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqSemRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSemRen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The semantic equality of regions is kept by renaming (notes/concurrent/model.md 5.1)

The denotation of a renamed region is the denotation at the renamed environment, and so is the
postcondition of a renamed label type.  So an equation that holds of an equality of thread trees
holds after a renaming of its context: no law of the equality is used.

* `ThrModel.renEnv_eq`: a renaming denotes the same map of environments in the model of parts.
* `postD_ren`: the postcondition of a renamed label type.
* `CEqReg.ren`: `Γ | k : L ⊨ r = r' : P` gives `Δ | k : Lρ ⊨ rρ = r'ρ : Pρ`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S}

/-- A renaming denotes the same map of environments in the two models. -/
theorem ThrModel.renEnv_eq (T : ThrModel I) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    T.parts.renEnv ρ δ = I.renEnv ρ δ :=
  ThrModel.proof_renEnv_eq T ρ δ

/-- The names of a renamed environment are names of the environment. -/
theorem Model.supp_renEnv (ρ : Ren Γ Δ) (δ : I.env Δ) :
    supp (𝔸 := 𝔸) (I.renEnv ρ δ) ⊆ supp δ :=
  Model.proof_supp_renEnv ρ δ

/-- The postcondition of a renamed label type. -/
theorem postD_ren {l : S.LTy} (L : LTyR T.parts Γ l) (ρ : Ren Γ Δ) (δ : I.env Δ) (o : Obs) :
    postD (L.ren ρ) δ o = postD L (I.renEnv ρ δ) o :=
  proof_postD_ren L ρ δ o

/-- **The semantic equality of regions is kept by renaming.** -/
theorem CEqReg.ren {E : EqSem T} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} (h : CEqReg E L r r' P) (ρ : Ren Γ Δ) :
    CEqReg E (L.ren ρ) (r.ren ρ) (r'.ren ρ) (P.ren ρ) :=
  CEqReg.proof_ren h ρ

end Ref

end SSA
