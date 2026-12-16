module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHoles.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- The filling by a region: its tree at the environment. -/
noncomputable def regFill9BA (r : CTm9BA T Γ ξ l .reg) : Pool.Fill 𝔸 I.sig T.Fml (regHolesD16 I Γ l) :=
  fun _ γo => r.den γo.1

/-- The filling by a region has no name. -/
theorem regFill_supports9BA (r : CTm9BA T Γ ξ l .reg) :
    Pool.Fill.Supports (∅ : Finset 𝔸) (regFill9BA r) := fun _ π _ γo =>
  CTm9BA.den_smul π r γo.1

variable {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

/-- A valid region has the type of the hole. -/
theorem CValidReg9BA.has (h : CValidReg9BA L r P) :
    Pool.Fill.HasRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) :=
  ⟨regFill_supports9BA r, fun _ γo D p _ hγ hp hm =>
    h γo.1 (p, γo.2) hm D (supp_env_subsetD16 hγ) hp⟩

end Ref

end SSA
