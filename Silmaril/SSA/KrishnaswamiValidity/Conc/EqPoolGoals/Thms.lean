module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolGoals.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.EqPoolGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolGoals.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Assembly

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLeD16 T)

/-- **The laws, from the goals.**  The equality of pools satisfies the laws if the goals for the
laws of threads and locks hold and, for each instance of a law that is not a law of threads whose
two sides are valid, the pools of the two sides show the same. -/
theorem Graded.sat_ofPool {Es : EffSemD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T} (hThr : Graded.PoolThreadLaws T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, Graded.CLaw 𝓔 Ax (fun j => j.Valid Es) false L s s' P → CValidReg9BA L s P →
      CValidReg9BA L s' P → PoolEqAt9BA s s' P) :
    (EqSemD16.ofPool T hE hI hW1 hL hdag).SatGraded Es 𝓔 Ax true :=
  Graded.proof_sat_ofPool hE hI hW1 hL hdag hThr hIn

end Assembly

end Ref

end SSA
