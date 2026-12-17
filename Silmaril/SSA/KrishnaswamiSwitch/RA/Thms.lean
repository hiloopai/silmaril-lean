module

public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.AdequacyRuns.Thms
public import Silmaril.SSA.KrishnaswamiSwitch.Conc.Thms
import Batteries.Tactic.Alias

/-!
# Release-acquire soundness and scheduler triples

Neel Krishnaswami, *ssa-v2*, revision `945d621412185caf8742b5dff0f7ac512a6180b3`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/krishnaswami-switch.md`.

The plain partial interpretation uses SC validity on runs through erasure.
The by-thread interpretation retains native safety with effects on the order.
-/

public section

namespace SSA.V945d6214

/-! ## Effects on the run order -/

alias RAV.run_tripleTotal_std := SSA.Vccc6d3b1.RAV.run_tripleTotal_runs_std_det
alias RAV.run_triple_std := SSA.Vccc6d3b1.RAV.run_triple_runs_std_det
alias RAV.run_triple_std_noRo := SSA.Vccc6d3b1.RAV.run_triple_runs_std_noRo
alias RAV.run_triple_std_ofLaws := SSA.Vccc6d3b1.RAV.run_triple_runs_std
alias RAV.sound_ra_std := SSA.V63e9a0d7.RAV.sound_ra_order_runs_std_det
alias RAV.sound_ra_std_ofLaws := SSA.V63e9a0d7.RAV.sound_ra_order_runs_std
alias Ref.CDerOn.run_tripleTotal_ra := SSA.Vccc6d3b1.Ref.CDerOn.run_tripleTotal_ra_runs
alias Ref.CDerOn.run_triple_ra := SSA.Vccc6d3b1.Ref.CDerOn.run_triple_ra_runs
alias Ref.CDerOn.sound_ra := SSA.V63e9a0d7.Ref.CDerOn.sound_ra_order_runs
alias Ref.CJudg.semIn_raRuns := SSA.V63e9a0d7.Ref.CJudg.semInOrder_raRuns

/-! ## Threadwise safety and segment effects -/

alias RAV.run_tripleTotal_std_seg := SSA.RunOrder.RAV.run_tripleTotal_std
alias RAV.run_triple_std_seg := SSA.RunOrder.RAV.run_triple_std
alias RAV.sound_ra_std_seg := SSA.RunOrder.RAV.sound_ra_std
alias Ref.CDerOn.exits_frame_ra_seg := SSA.RunOrder.Ref.CDerOn.exits_frame_ra
alias Ref.CDerOn.run_tripleTotal_ra_seg := SSA.RunOrder.Ref.CDerOn.run_tripleTotal_ra
alias Ref.CDerOn.run_triple_ra_seg := SSA.RunOrder.Ref.CDerOn.run_triple_ra
alias Ref.CDerOn.sound_ra_seg := SSA.RunOrder.Ref.CDerOn.sound_ra
alias Ref.CJudg.SemSeg.rSafe := SSA.Designated.Ref.CJudg.Sem.rSafe

/-! ## RA safety by thread, SC equations on runs and segment effects -/

alias RAV.sound_ra_std_runsSeg := SSA.RunOrder.RAV.sound_ra_runs_std
alias Ref.CDerOn.rsafe_ty_runsSeg := SSA.RunOrder.Ref.CDerOn.rsafe_ty_runs
alias Ref.CDerOn.sound_ra_runsSeg := SSA.RunOrder.Ref.CDerOn.sound_ra_runs

/-! ## Threadwise safety and effects on the run order -/

alias RAV.sound_ra_std_byThread := SSA.V4b3f8f5b.RAV.sound_ra_order_std
alias Ref.CDerOn.rsafe_ty_byThread := SSA.V4b3f8f5b.Ref.CDerOn.rsafe_ty_order
alias Ref.CDerOn.sound_ra_byThread := SSA.V4b3f8f5b.Ref.CDerOn.sound_ra_order

end SSA.V945d6214
