module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Program
public import Silmaril.SSA.NativeRunContracts.RA
import Silmaril.SSA.Krishnaswami7f394f5c.Std.TotCl.Thms
import Silmaril.SSA.Krishnaswami7f394f5c.RA.AdequacyRuns.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Typing

/-! From native safety to Neel Krishnaswami's concrete non-atomic RA pool. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime

open _root_.SSA Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std (thr model ax specs)
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref (CDerOn CRule)
open NativeRunContracts RAGhostFree
open scoped ProdAlg

theorem derived (μ : Mode) :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (judgment μ) :=
  Proofs.derived μ

/-- Both the safety and effect contracts hold in each mode. -/
theorem native (μ : Mode) : (validContract (sc (thr Nat)) (judgment μ)).Valid :=
  valid_of_sem ((sem_iff _ _).2 (SSA.V7f394f5c.SC.Std.CDerOn.sound_std (derived μ)))

variable {N : Type} [DecidableEq N] [Infinite N]
variable {A : SSA.Std.sigD16.Ty} {r : CTm (thr N) [] .nil (.arr A) .reg}
  {P : CAssn (thr N) []} {Q : CAssn (thr N) [A]} {φ : Fx} {ε : (eff N).E []}

/-- Native partial safety alone suffices, without a derivation or an effect premise.
The triple preserves an arbitrary passive history frame and checks every exit. -/
theorem triple_of_native
    (h : (safeContract (sc (thr N)) (.reg .part (.arr A Q φ) r P ε : SSA.Vff77e904.Ref.CJudg _ (eff N))).Valid) :
    SSA.RAV.RPoolTripleV (SSA.RAV.mach N) (target r) ((SSA.RAV.over N).upPre (entries P))
      (SSA.RAV.plusR ((SSA.RAV.over N).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (RelabelSound.ETm.poolTripleV_den₀_iff (T := thr N) r.erased _ RelabelSound.RAV.overT_restrict_ghostIncl).1
    ((Vccc6d3b1.Ref.scRuns_run_triple_ra (SSA.RAV.overT N) (regionSafety_iff.1 h)
      (fun _ p => p)).erases Vff77e904.RAV.overT_rstutters (CTm.perases_erased r PUnit.unit))

/-- No safety premise on the dispatcher. Even the entire initial memory can be stale. -/
theorem no_faults (V : SSA.RA.View Nat) (g : SSA.RAV.Mem Nat) :
    ¬ SSA.RAV.RPoolFaults (SSA.RAV.mach Nat) (target program, SSA.RAV.Views.init V) g :=
  let h := ((safety_effects_iff _ _).1 (native .part)).1
  (triple_of_native h V SepAlg.emp g g ⟨⟨rfl, rfl⟩, SSA.RAV.cur_emp V⟩
    (SepAlg.join_comm (SepAlg.join_emp g))).1

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime
