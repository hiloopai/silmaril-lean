module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.JudgSem.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSem.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

namespace SSA.Specified

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

section SafeIn

variable {Sg : Specs I.toInterpretation}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

theorem CJudg.proof_safeIn_sc (j : CJudg T 𝓔) : CJudg.SafeIn (scSafety hE hI hW1 hL hSg) j ↔ j.Safe := by
  cases j with
  | reg μ L r P ε => cases μ <;> exact Iff.rfl
  | lab μ L t M => cases μ <;> exact Iff.rfl
  | eqReg b L r r' P => exact Iff.rfl
  | eqLab b L t t' M => exact Iff.rfl

end SafeIn

end Ref

end SSA.Specified
