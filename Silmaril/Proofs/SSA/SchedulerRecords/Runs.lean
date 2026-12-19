module

public import Silmaril.Proofs.SSA.SchedulerRecords.Results
import Silmaril.SSA.SchedulerRecords.Observable.Thms
import Silmaril.Proofs.SSA.SchedulerRecords.Types
import Silmaril.SSA.AllocationFreshness.Step.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Example.Proofs
open Ref SSA.Std ReturningRecords.Scheduler Nom
open ReturningRecords.Example (Loc K)
open Silmaril.SSA.AssertionCompleteness (realize)
variable {Γ : Ctx sig}
local notation "I" => model ℕ

open BasePreservation.Escape

theorem sample (n : ℕ) (b : Bool) :
    let w := Heap.single 9 (.num n)
    let o := Res.mk ∅ (6, w)
    let a := Res.mk {10} (10, w.set 10 (.name 6))
    o ≠ a ∧ (model ℕ).M.ExitsTo ((term (Γ := []) b).den () 6) w o ∧
      (model ℕ).M.ExitsTo ((term (Γ := []) b).den () 6) w a := by
  let w := Heap.single 9 (.num n)
  have hw : w ∈ (inputs n .none).at () 6 := ⟨9, rfl⟩
  have h := cut (RecordBasis.Example.cell n) true .none
  have first : Proven (.eqLab exits (term b) (term true) (inputs n .none)) := by
    cases b
    · exact h.1.transLab h.2
    · exact h.2.symmLab.transLab h.2
  let p := fun r => realize I (impl (Γ := []) true r)
  have second : Proven (.eqLab exits (term true) (choose p) (inputs n .none)) :=
    SchedulerRecords.Proofs.lift (normal true) (BasePreservation.Endpoints.label (fun _ _ _ _ x => x) first).2
  have e := events_eq (SchedulerRecords.Proofs.sound (first.transLab second)) hw
  have run (r : Bool) (y : Res ℕ ((model ℕ).lab K × Heap ℕ))
      (a : (model ℕ).M.ExitsTo ((p r).den () 6) w y) :
      (model ℕ).M.ExitsTo ((term (Γ := []) b).den () 6) w y := by
    change some y ∈ events (term (Γ := []) b) () 6 w
    rw [e]
    exact (choice_events _ _ _ _).mpr ⟨r, a⟩
  refine ⟨fun g => ?_, run false _ ⟨_, _, _, .ret _ _, rfl⟩, run true _ ?_⟩
  · have bad := (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty g.symm).1).1
    cases bad
  · let v : Tm sig .pure [Loc] (.base .val) := .pop (S := sig) .ptr (.var .z)
    let r : RTm I [Loc, Loc] K .reg := .app .stoup (.var .z)
    have a := AllocationFreshness.alloc_exit v r ((), 6) w 10 (a := 10)
      (by simp only [r, RTm.den, Model.val_var]; rfl)
      (by simp [w, Heap.supp_single, Val.supp_num])
      (by simp [supp_prod, supp_punit, supp_name])
    have eq : (model ℕ).val v ((), 6) = .name 6 := by
      simp only [v, Model.val]
      rfl
    rw [eq] at a
    exact ⟨_, _, _, a, rfl⟩

end SSA.SchedulerRecords.Example.Proofs
