module

import Silmaril.SSA.NoStartRO.Thms
import Silmaril.SSA.KrishnaswamiPartialRo.Std.Corollaries.Thms

/-! Connect the independent counterexample to Neel Krishnaswami's
actual judgement before the switch to hereditary total validity. -/

namespace SSA.NoStartRO.Judgments

open Example Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- In this version the total typing uses the original threadwise test. -/
theorem original :
    (Vff77e904.Ref.CJudg.reg (𝓔 := Vff77e904.SC.Std.eff A) .tot out program pre Fx.one).Sem
      (fun _ => poolEqRuns A) :=
  ⟨thread_total, effect⟩

theorem strengthenedPartial :
    (Vff77e904.Ref.CJudg.reg (𝓔 := Vff77e904.SC.Std.eff A) .part strengthened program inputs
      (Fx.one.both Fx.one)).Sem (fun _ => poolEqRuns A) :=
  ⟨partial_valid, V4b3f8f5b.SC.CEffRegR.roInv Heap.w1 effect Fx.one⟩

theorem notStrengthenedTotal :
    ¬ (Vff77e904.Ref.CJudg.reg (𝓔 := Vff77e904.SC.Std.eff A) .tot strengthened program inputs
      (Fx.one.both Fx.one)).Sem (fun _ => poolEqRuns A) :=
  fun h => invalid program (fun γ => SSA.Ref.scTot_validAt_cl (h.1 γ))

/-- Substituting hereditary safety into the old total read-only clause
does not restore it. The exhibited exit and invariant both ignore locksets. -/
theorem notHereditaryRule : ¬ V4b3f8f5b.Ref.SafeRel.RoInvAtR (SSA.Ref.scTotCl (thr A)) .tot :=
  fun law => invalid program (law hereditary effect trivial (fun _ => pre_free) Fx.one)

end SSA.NoStartRO.Judgments
