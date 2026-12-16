module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Judg.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Judg

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Judg.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T}

section SafeIn

variable {Sg : SpecsD16 I}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- In the relation of SC the safety clause is `CJudg.Safe`. -/
theorem CJudg9BA.safeIn_sc (j : CJudg9BA T 𝓔) : j.SafeIn (scSafety hE hI hW1 hL hSg) ↔ j.Safe :=
  CJudg9BA.proof_safeIn_sc hE hI hW1 hL hSg j

theorem scSafety_toSC : (scSafety hE hI hW1 hL hSg).ToSC 𝓔 :=
  fun j => (CJudg9BA.safeIn_sc hE hI hW1 hL hSg j).1

end SafeIn

end Ref

end SSA
