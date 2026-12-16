module

public import Silmaril.SSA.Krishnaswami.Ref.Axiom.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Judge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Axiom.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S} {l : S.LTy}

/-- Substitution in a label type. -/
def LTyRD16.substS (L : LTyRD16 I Γ l) (σ : Subst Γ Δ) : LTyRD16 I Δ l :=
  L.map (I.substEnv σ) (I.substEnv_smul σ)

end Ref

end SSA
