module

public import Silmaril.SSA.Krishnaswami.Ref.Judge.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Axiom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Region axioms (note 4.7, rule `ax`; theory 0.5 (I3)–(I5))

A valid equation stays valid under a substitution of values and under a frame.  So the
rule `ax` is sound when every region axiom of the signature is valid.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S} {l : S.LTy}

/-- Substitution in a label type. -/
def LTyR.substS (L : LTyR I Γ l) (σ : Subst Γ Δ) : LTyR I Δ l :=
  L.map (I.substEnv σ) (I.substEnv_smul σ)

end Ref

end SSA
