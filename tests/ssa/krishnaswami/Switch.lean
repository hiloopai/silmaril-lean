module

import Silmaril.SSA.KrishnaswamiSwitch.Thms

/-! Neel Krishnaswami, *ssa-v2*, decision 72 at `945d6214`.
Use all three meanings in one import. No global names have been reassigned. -/

namespace SSA.SwitchClient

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.Ref (CRuleD16)

variable {N : Type} [DecidableEq N] [Infinite N]

-- The standard theorem checks only the rules that the selection enables.
example {j : CJudg (thr N) (eff N)} {R : Bool → CRuleD16 → Prop}
    (hU : ∀ b, R b .fixUnif → (poolEqRuns N).Unif)
    (hRoT : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr N)) .tot)
    (d : RunOrder.Ref.CDerOn (specs N).lift (eff N) (ax N) R j) :
    V945d6214.Ref.CJudg.Sem (fun _ => poolEqRuns N) j :=
  V945d6214.SC.Std.CDerOn.sound_std hU hRoT d

-- Allocation, read and free versus immediate return of 7, with no rule guards.
example :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model N).Mt (thr N).sem
      (regTy lty7 (Designated.Ref.obsA (thr N) [] ⊤ ∅)) ∅ (regFill prog3) (regFill exit7) :=
  V945d6214.SC.Std.prog3_ctxEq

-- The earlier predicates still take an interpretation of segment effects.
example : @V945d6214.Ref.CJudg.SemSeg = @Designated.Ref.CJudg.Sem := rfl
example : @V945d6214.Ref.CJudg.SemRunsSeg = @Designated.Ref.CJudg.SemRuns := rfl
example : @V945d6214.Ref.CJudg.Sem = @V4b3f8f5b.Ref.CJudg.SemOrder := rfl

-- Identical last names can refer to different RA premises.
example : @V945d6214.RAV.run_triple_std = @Vccc6d3b1.RAV.run_triple_runs_std_det := rfl
example : @V945d6214.RAV.run_triple_std_seg = @RunOrder.RAV.run_triple_std := rfl
example : @V945d6214.RAV.sound_ra_std_byThread = @V4b3f8f5b.RAV.sound_ra_order_std := rfl

end SSA.SwitchClient
