module

public import Silmaril.SSA.RunEffectSound.Defs
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Thms

/-! Neel Krishnaswami's simultaneous SC judgment at `91606423ed9193770e48350c67aa21fd6071f21c`.
These Silmaril corollaries use his frozen rule syntax and the SC heap. -/

public section

namespace SSA.RunEffects

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom
open scoped ProdAlg

namespace Judgment.Proofs

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {j : CJudg T 𝓔}

/-- The two interpretations agree at every judgment, including both
flags of an equation. No assumption about primitive laws is needed. -/
theorem semOrder_iff (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) :
    Meaning j ↔ j.SemOrder (fun _ => SSA.SC.EqSemRuns.pool T he hi hw hl) := by
  cases j with
  | reg μ => cases μ <;> exact Reserved.Reg.author_iff
  | lab μ => cases μ <;> exact Reserved.Lab.author_iff
  | eqReg => rfl
  | eqLab => rfl
end Judgment.Proofs

end SSA.RunEffects
