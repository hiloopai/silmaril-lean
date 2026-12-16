module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.JudgSem.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.JudgSem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSem.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T}

section SafeIn

variable {Sg : SpecsD16 I}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- In the relation of SC the safety clause is `CJudg.Safe`. -/
theorem Graded.CJudg.safeIn_sc (j : Graded.CJudg T 𝓔) : j.SafeIn (scSafety hE hI hW1 hL hSg) ↔ j.Safe :=
  Graded.CJudg.proof_safeIn_sc hE hI hW1 hL hSg j

theorem Graded.scSafety_toSC : (scSafety hE hI hW1 hL hSg).ToSCGraded 𝓔 :=
  fun j => (Graded.CJudg.safeIn_sc hE hI hW1 hL hSg j).1

end SafeIn

end Ref

end SSA
