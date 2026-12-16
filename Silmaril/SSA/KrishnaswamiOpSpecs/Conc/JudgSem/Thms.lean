module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.JudgSem.Defs
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Conc.JudgSem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSem.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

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

/-- In the relation of SC the safety clause is `CJudg.Safe`. -/
theorem CJudg.safeIn_sc (j : CJudg T 𝓔) : CJudg.SafeIn (scSafety hE hI hW1 hL hSg) j ↔ j.Safe :=
  CJudg.proof_safeIn_sc hE hI hW1 hL hSg j

theorem scSafety_toSC : (scSafety hE hI hW1 hL hSg).ToSC 𝓔 :=
  fun j => (CJudg.safeIn_sc hE hI hW1 hL hSg j).1

end SafeIn

end Ref

end SSA.Specified
