module

public import Silmaril.SSA.RunEffectSound.Defs
public import Silmaril.SSA.RunCong.Interface.Thms
public import Silmaril.SSA.RunEffects.SegmentBridge.Thms

/-! Combine the two SC domain inclusions in Neel Krishnaswami's four
judgments. Typings use (E5) and equations use the names post. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {j : CJudg T 𝓔}

/-- Move an SC judgment to the run domain. Both flags already use the
two-sided run order, and the segment interpretation is the standard one. -/
theorem of_segment_sem (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (h : j.Sem (fun _ => EqSem.poolR T he hi hw hl) (EffSem.std he hi hw hl)) : Meaning j := by
  cases j with
  | reg μ L r P ε =>
    exact Reserved.Typed.of_segments (j := .reg μ L r P ε) h0 trivial h
  | lab μ L t N =>
    exact Reserved.Typed.of_segments (𝓔 := 𝓔) (j := .lab μ L t N) h0 trivial h
  | eqReg => exact PoolRelRuns.Reg.of_poolR h
  | eqLab => exact PoolRelRuns.Lab.of_poolR h

end SSA.RunEffects.Judgment.Proofs
