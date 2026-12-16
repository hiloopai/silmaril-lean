module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolGoals.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqPoolGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolGoals.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- Two regions whose trees show the same as pools, wherever both are safe, show the same at each
part of a precondition at which both are valid. -/
theorem poolEqAt_ofRev {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg} {P : CAssn T Γ}
    (hv : CValidRegRev L s P) (hv' : CValidRegRev L s' P)
    (h : ∀ γ, PoolEqTRev T (s.den γ) (s'.den γ)) : PoolEqAt s s' P :=
  proof_poolEqAt_ofRev hv hv' h

section Assembly

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLeRev T)

/-- **The laws, from the goals.**  The equality of pools satisfies the laws if the goals for the
laws of threads and locks hold and, for each instance of a law that is not a law of threads whose
two sides are valid, the pools of the two sides show the same. -/
theorem sat_ofPoolRev {Es : EffSem I} {𝓔 : CEffAlgRev T} {Ax : CAx T} (hThr : PoolThreadLawsRev T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, CLawRev 𝓔 Ax (fun j => j.Valid Es) false L s s' P → CValidRegRev L s P →
      CValidRegRev L s' P → PoolEqAt s s' P) :
    (EqSemRev.ofPool T hE hI hW1 hL hdag).Sat Es 𝓔 Ax true :=
  proof_sat_ofPoolRev hE hI hW1 hL hdag hThr hIn

end Assembly

end Ref

end SSA
