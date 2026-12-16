module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolGoals.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqPoolGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolGoals.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- Two regions whose trees show the same as pools, wherever both are safe, show the same at each
part of a precondition at which both are valid. -/
theorem poolEqAt_of9BA {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (hv : CValidReg9BA L s P) (hv' : CValidReg9BA L s' P)
    (h : ∀ γ, PoolEqTD16 T (s.den γ) (s'.den γ)) : PoolEqAt9BA s s' P :=
  proof_poolEqAt_of9BA hv hv' h

/-- Sequencing: `c ; x. r`. -/
theorem den_seq9BA {A : S.Ty} (c : CTm9BA T Γ ξ (.arr A) .reg) (r : CTm9BA T (A :: Γ) ξ.c l .reg)
    (γ : I.env Γ) :
    (CTm9BA.slet (.lam r) c).den γ = Tree.bind (c.den γ) fun a => r.den (γ, a) :=
  proof_den_seq9BA c r γ

section Assembly

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLeD16 T)

/-- **The laws, from the goals.**  The equality of pools satisfies the laws if the goals for the
laws of threads and locks hold and, for each instance of a law that is not a law of threads whose
two sides are valid, the pools of the two sides show the same. -/
theorem sat_ofPool9BA {Es : EffSemD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T} (hThr : PoolThreadLaws9BA T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, CLaw9BA 𝓔 Ax (fun j => j.Valid Es) false L s s' P → CValidReg9BA L s P →
      CValidReg9BA L s' P → PoolEqAt9BA s s' P) :
    (EqSemD16.ofPool T hE hI hW1 hL hdag).Sat9BA Es 𝓔 Ax true :=
  proof_sat_ofPool9BA hE hI hW1 hL hdag hThr hIn

end Assembly

end Ref

end SSA
