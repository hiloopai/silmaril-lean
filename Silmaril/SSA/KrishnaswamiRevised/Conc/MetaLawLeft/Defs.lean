module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaBetaLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLawLeft.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- The effect of the rest of a region is below the effect of the region. -/
theorem CEffAlgRev.le_seq_right (P : CAssn T Γ) (g ε : 𝓔.E Γ) : 𝓔.le P ε (𝓔.seq g ε) :=
  𝓔.le_trans (𝓔.one_seq' P ε) (𝓔.seq_mono (𝓔.one_le P g) (𝓔.le_refl P ε))

/-! ### `inhale-exhale` -/

/-- Shrinking the set of environments that admit a state preserves an effect
comparison (F6). In the revised standard model, the order depends on whether
this set is empty. See `SSA.Std.eff_leEnvRev`. -/
def CEffAlgRev.LeEnv (𝓔 : CEffAlgRev T) : Prop :=
  ∀ {Γ : Ctx S} {P P' : CAssn T Γ} {ε ε' : 𝓔.E Γ}, 𝓔.le P ε ε' →
    (∀ γ, (P'.sat γ).Nonempty → (P.sat γ).Nonempty) → 𝓔.le P' ε ε'

end Ref

end SSA
