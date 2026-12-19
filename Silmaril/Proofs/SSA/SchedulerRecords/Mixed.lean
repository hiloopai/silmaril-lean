module

public import Silmaril.SSA.SchedulerRecords.Limits.Defs
public import Silmaril.SSA.SchedulerRecords.Thms
import Silmaril.Proofs.SSA.SchedulerRecords.Types
import Silmaril.SSA.WitnessCuts.Clients.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Limits.Proofs
open SSA.Std Ref BasePreservation.Escape ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (realize)
local notation "I" => model ℕ
open SepAlg WitnessCuts

private theorem returnBit (b : Bool) : Proven (.lab .tot (exit ℕ []) (realize I (report b)) allInputs) := by
  have h : Proven (.reg .tot (exit ℕ []).wk (.app .stoup (bit b)) (.top (Γ := [Addr])) Fx.none) :=
    .conseq (.app .stoup (bit b) (Fx.le_none _)) (fun _ _ _ => trivial)
  exact .lam h

theorem total (s : Bool) : Proven (.lab .tot (exit ℕ []) (twice s) allInputs) :=
  typed (M := allInputs) (fun b => typed (M := allInputs) (fun c => returnBit (s && (b != c))))

private theorem collapses (s b : Bool) :
    Proven (.eqLab (exit ℕ []) (resolve b (twice s)) (realize I (report false)) allInputs) := by
  have h := total s
  have a := peel h b
  have d := peel (branches h b) b
  have e := a.transLab d
  cases b <;> cases s <;> exact e

theorem both (b : Bool) :
    Proven (.eqLab (exit ℕ []) (resolve b (twice false)) (resolve b (twice true)) allInputs) :=
  (collapses false b).transLab (collapses true b).symmLab

private theorem plain : Nonallocating (twice true) := by
  refine ⟨scheduled (fun b => scheduled (fun c => report (true && (b != c)))), ?_, rfl⟩
  dsimp [scheduled, route, jump, report, ConcurrentSyntax.Within, In]
  simp

private noncomputable abbrev zero : LTyR I [] Exit := .arr Bit (Assn.eqTop (bit false)) .one

private theorem onlyZero : Proven (.lab .part zero (twice false) allInputs) := by
  have a : Proven (.reg .part zero.wk (.app .stoup (bit false)) (.top (Γ := [Addr])) Fx.none) :=
    .conseq (.app .stoup (bit false) (Fx.le_none _)) (by
      rintro ⟨γ, x⟩ w _
      change (model ℕ).val (bit (Γ := [Addr]) false) (γ,x) = (model ℕ).val (bit (Γ := []) false) γ
      dsimp [bit]
      simp [Model.val])
  have b : Proven (.lab .part zero (realize I (report false)) allInputs) := .lam a
  exact typed (M := allInputs) (fun _ => typed (M := allInputs) (fun _ => b))

/-- Agreement would force the mixed reply to satisfy the constant
exit contract. Invert both choices to recover that very branch. -/
theorem disagree : ¬ AgreeLab (twice false) (twice true) allInputs := by
  intro same
  have h := ValidLab.typ (SchedulerRecords.Proofs.sound onlyZero)
  have k := ((Fits.of_typ h).transfer same).typing plain
  have d : Proven (.lab .part zero (realize I (report true)) allInputs) :=
    branches (branches k false) true
  have t := ValidLab.typ (SchedulerRecords.Proofs.sound d) () 6
  have run : (model ℕ).M.Exits ((realize I (report true)).den () 6) emp ∅ (Sum.inr ()) emp := by
    dsimp [report, bit, realize, RTm.den]
    simp only [Model.val]
    exact .ret _ _
  obtain ⟨_, _, e⟩ := t.exits (zero.supports_post ()) trivial (join_emp emp) run (Finset.disjoint_empty_left _)
  change Sum.inr () = (model ℕ).val (bit (Γ := []) false) () at e
  dsimp [bit] at e
  simp [Model.val] at e

end SSA.SchedulerRecords.Limits.Proofs
