module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolGoals.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqPoolGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolGoals.lean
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
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- Two regions whose trees show the same as pools, wherever both are safe, show the same at each
part of a precondition at which both are valid. -/
theorem poolEqAt_of {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hv : CValidReg L s P) (hv' : CValidReg L s' P)
    (h : ∀ γ, PoolEqT T (s.den γ) (s'.den γ)) : PoolEqAt s s' P :=
  proof_poolEqAt_of hv hv' h

/-- The value of a weakened value. -/
theorem val_wk' {A B : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) (b : I.ty B) :
    I.val (v.wk (B := B)) ((γ, b) : I.env (B :: Γ)) = I.val v γ := by
  rw [Interpretation.val_ren, Interpretation.renEnv_wk]

/-- Sequencing: `c ; x. r`. -/
theorem den_seq {A : S.Ty} (c : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg)
    (γ : I.env Γ) :
    (CTm.slet (.lam r) c).den γ = Tree.bind (c.den γ) fun a => r.den (γ, a) :=
  proof_den_seq c r γ

section Assembly

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLe T)

/-- **The laws, from the goals.**  The equality of pools satisfies the laws if the goals for the
laws of threads and locks hold and, for each instance of a law that is not a law of threads whose
two sides are valid, the pools of the two sides show the same. -/
theorem sat_ofPool {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} (hThr : PoolThreadLaws T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, CLaw 𝓔 Ax (fun j => j.Valid Es) false L s s' P → CValidReg L s P →
      CValidReg L s' P → PoolEqAt s s' P) :
    (EqSem.ofPool T hE hI hW1 hL hdag).Sat Es 𝓔 Ax true :=
  proof_sat_ofPool hE hI hW1 hL hdag hThr hIn

end Assembly

end Ref

end SSA.Designated
