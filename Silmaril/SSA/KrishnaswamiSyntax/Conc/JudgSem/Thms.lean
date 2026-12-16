module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.JudgSem.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Conc.JudgSem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSem.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {𝓔 : CEffAlg T}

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

end SSA.Interpreted
