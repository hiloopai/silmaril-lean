module

public import Silmaril.SSA.SchedulerRecords.Limits.Defs
public import Silmaril.SSA.SchedulerRecords.Thms
import Silmaril.SSA.BasePreservation.InlineModel.Thms
import Silmaril.Proofs.SSA.SchedulerRecords.Types

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Limits.Proofs
open SSA.Std Ref BasePreservation.Escape ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (realize)
local notation "I" => model ℕ
open BasePreservation BaseStructure JointExits ObservedBlock.Example

theorem stable (n : ℕ) (s : Bool) : Stable (handler n s) := by
  intro b
  cases b <;> cases s <;> rfl

theorem opening (n : ℕ) (φ : Fx) :
    Proven (comparison n φ) ∧ ¬ Proven (wk Addr (comparison n φ)) := by
  obtain ⟨yes, _, no⟩ := InlineModel.label_counterexample ℕ n φ
  let L : LTyR I Params (.arr .unit) := .arr .unit .top .one
  let M : LTyR I Params In := .arr Addr (input ℕ).wk φ
  constructor
  · apply assemble
    rintro (_ | _)
    · exact yes
    · have d : Proven (.reg .part L.wk (.app .stoup .unit) ((input ℕ).wk (A := Addr)) Fx.none) :=
        .conseq (.app .stoup .unit (Fx.le_none _)) (fun _ _ _ => trivial)
      have a : Proven (.lab .part L (handler n false true) (M.set .none)) := .lam d
      exact a.reflLab.effEqLab rfl (LTyR.set_set ..)
  · intro h
    change Proven (.eqLab L.wk (choose (handler n false)).wk (choose (handler n true)).wk (M.wk (A := Addr))) at h
    rw [choose_wk, choose_wk] at h
    have cmp := (equation_iff (stable n false).wk (stable n true).wk).mp h false
    exact no cmp

theorem tests (n : ℕ) (φ : Fx) :
    (wk Addr (comparison n φ)).Valid ∧ ∀ b, (resolveJudg b (wk Addr (comparison n φ))).Valid := by
  let d := (opening n φ).1
  refine ⟨Weakening.valid_wk (heapSubst ℕ) (SchedulerRecords.Proofs.sound d) Addr, fun b => ?_⟩
  have h := Weakening.valid_wk (heapSubst ℕ) (SchedulerRecords.Proofs.sound (preserve b d)) Addr
  have eq := h
  dsimp [comparison, wk, resolveJudg, RTm.wk] at eq ⊢
  simpa only [resolve_ren] using eq

end SSA.SchedulerRecords.Limits.Proofs
