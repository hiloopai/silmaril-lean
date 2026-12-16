module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolGoals.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqPoolGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolGoals.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

/-- Two regions whose trees show the same as pools, wherever both are safe, show the same at each
part of a precondition at which both are valid. -/
theorem poolEqAt_ofD16 {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (hv : CValidRegD16 L s P) (hv' : CValidRegD16 L s' P)
    (h : ∀ γ, PoolEqTD16 T (s.den γ) (s'.den γ)) : PoolEqAtD16 s s' P :=
  proof_poolEqAt_ofD16 hv hv' h

/-- The value of a weakened value. -/
theorem val_wk'D16 {A B : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) (b : I.ty B) :
    I.val (v.wk (B := B)) ((γ, b) : I.env (B :: Γ)) = I.val v γ :=
  proof_val_wk'D16 v γ b

/-- Sequencing: `c ; x. r`. -/
theorem den_seqD16 {A : S.Ty} (c : CTmD16 T Γ (.arr A) .reg) (r : CTmD16 T (A :: Γ) l .reg)
    (γ : I.env Γ) :
    (CTmD16.slet (.lam r) c).den γ = Tree.bind (c.den γ) fun a => r.den (γ, a) :=
  proof_den_seqD16 c r γ

section Assembly

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLeD16 T)

/-- **The laws, from the goals.**  The equality of pools satisfies the laws if the goals for the
laws of threads and locks hold and, for each instance of a law that is not a law of threads whose
two sides are valid, the pools of the two sides show the same. -/
theorem sat_ofPoolD16 {Es : EffSemD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T} (hThr : PoolThreadLawsD16 T Es 𝓔)
    (hIn : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ}, CLawD16 𝓔 Ax (fun j => j.Valid Es) false L s s' P → CValidRegD16 L s P →
      CValidRegD16 L s' P → PoolEqAtD16 s s' P) :
    (EqSemD16.ofPool T hE hI hW1 hL hdag).Sat Es 𝓔 Ax true :=
  proof_sat_ofPoolD16 hE hI hW1 hL hdag hThr hIn

end Assembly

end Ref

end SSA
