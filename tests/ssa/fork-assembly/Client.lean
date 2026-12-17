module

import Silmaril.SSA.KrishnaswamiForkRuns.Std.EffOrderForkRuns.Thms

/-! Using Neel Krishnaswami's standard SC laws with return-set determinacy. -/

namespace SSA.V4b3f8f5b.SC.Std

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr A).parts Γ k} {s t : CTm (thr A) Γ ξ k .reg} {P : CAssn (thr A) Γ}

-- A valid instance of any enabled standard law gives the equation for either flag.
example {b : Bool}
    (law : SSA.RunOrder.Ref.CLaw (eff A) (ax A) Ref.CJudg.ValidOrder b L s t P)
    (hs : (scRuns (thr A)).ValidReg L s P) (ht : (scRuns (thr A)).ValidReg L t P) :
    CEqRegRuns (poolEqRuns A) L s t P :=
  satOrder_std_laws b law hs ht

-- Commuting the two branches of a choice, without a derivation or a safe prefix.
example (hs : (scRuns (thr A)).ValidReg L (CTm.choice s t) P)
    (ht : (scRuns (thr A)).ValidReg L (CTm.choice t s) P) :
    PoolEqAtRuns (CTm.choice s t) (CTm.choice t s) P :=
  (Ref.agreeAtRuns_flipSwap s t P).poolEqAtRuns
    SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked hs ht

variable {R : Bool → SSA.Ref.CRuleD16 → Prop}
  (det : ∀ b, R b .det → EqSemRuns.DetSoundOrder (poolEqRuns A))
  (unif : ∀ b, R b .fixUnif → (poolEqRuns A).Unif)
  (ro : ∀ b, R b .roInv → Ref.SafeRel.RoInvAtR (scTot (thr A)) .tot)

include det unif ro

example {j : CJudg (thr A) (eff A)}
    (h : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    Ref.CJudg.SemOrder (fun _ => poolEqRuns A) j :=
  CDerOn.soundOrder_std_laws det unif ro h

-- Keep the fork's own validity and transfer the effect of the inline body.
example (F G : FmlIn (thr A) Γ) (c : CTm (thr A) Γ ξ (.arr .unit) .reg)
    {ε ε' : (eff A).E Γ}
    (hf : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R
      (.reg .part L (.fork F G c (.join (.var .z) s.wk)) P ε))
    (hi : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R
      (.reg .part L (.slet (.lam s.wk) c) P ε')) :
    (scRuns (thr A)).ValidReg L (.fork F G c (.join (.var .z) s.wk)) P ∧
      CEffRegR L (.fork F G c (.join (.var .z) s.wk)) P ((eff A).fx ε') :=
  ⟨(CDerOn.reg_order_std_laws det unif ro hf).1,
    effR_forkJoin_of_der_runs det unif ro F G c s hf hi⟩

end SSA.V4b3f8f5b.SC.Std
