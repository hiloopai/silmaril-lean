module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.JudgSem.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.JudgSem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSem.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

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
theorem CJudg.safeIn_sc (j : CJudg T 𝓔) : j.SafeIn (scSafety hE hI hW1 hL hSg) ↔ j.Safe :=
  CJudg.proof_safeIn_sc hE hI hW1 hL hSg j

theorem scSafety_toSC : (scSafety hE hI hW1 hL hSg).ToSC 𝓔 :=
  fun j => (CJudg.safeIn_sc hE hI hW1 hL hSg j).1

end SafeIn

end Ref

end SSA.Designated
