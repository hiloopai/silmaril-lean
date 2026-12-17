module

import Silmaril.SSA.RunCong.StandardAssembly.Thms

/-! Clients of Silmaril’s specialization of Neel Krishnaswami’s SC law assembly. -/

namespace SSA.Designated.SC.Std

open SSA.Designated.Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

-- Apply satisfaction to a particular law. Validity is required on both sides.
example {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr A).parts Γ k} {s t : CTm (thr A) Γ ξ k .reg} {P : CAssn (thr A) Γ}
    {b : Bool} (law : SSA.RunOrder.Ref.CLaw (eff A) (ax A) (fun j => j.ValidOrder) b L s t P)
    (hs : (scRuns (thr A)).ValidReg L s P) (ht : (scRuns (thr A)).ValidReg L t P) :
    CEqRegRuns (poolEqRuns A) L s t P :=
  satOrder_std_single b law hs ht

-- The standard soundness theorem no longer needs a law assumption from the caller.
example {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (ds : DetSeq (thr A)) (df : DetLoop (thr A))
    (det : ∀ b, R b .det → (poolEqRuns A).DetSoundOrder)
    (unif : ∀ b, R b .fixUnif → (poolEqRuns A).Unif)
    (ro : ∀ b, R b .roInv → (scTot (thr A)).RoInvAtR .tot)
    {j : CJudg (thr A) (eff A)}
    (d : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    j.SemOrder (fun _ => poolEqRuns A) :=
  CDerOn.soundOrder_std ds df (fun b _ => satOrder_std_single b) det unif ro d

end SSA.Designated.SC.Std
