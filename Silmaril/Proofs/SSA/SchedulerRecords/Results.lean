module

public import Silmaril.Proofs.SSA.SchedulerRecords.Cuts
import Silmaril.SSA.HandlerChains.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Example.Proofs
open SSA.Std Ref BasePreservation.Escape ReturningRecords.Scheduler
open ReturningRecords.Example (Loc K loop direct)
open Silmaril.SSA.AssertionCompleteness (realize)
variable {Γ : Ctx sig}
local notation "I" => model ℕ

theorem joined (φ ψ : Fx) :
    Proven (.eqLab exits (term false) (term true) ((inputs 0 φ).meet (inputs 1 ψ))) := by
  have a := cut (RecordBasis.Example.cell 0) false φ
  have c := cut (RecordBasis.Example.cell 1) true ψ
  exact SchedulerRecords.meet (normal false) (normal true) (check _) (a.1.transLab a.2) (c.1.transLab c.2)

theorem hidden_key : RecordSaturation.hidden keyed = HandlerChains.Cells.both := by
  apply Assn.ext
  intro δ
  ext w
  change (∃ k : ℕ, w = Heap.single k (.num 0) ∨ w = Heap.single k (.num 1)) ↔ _
  exact exists_or

theorem hide (φ : Fx) :
    Proven (.eqLab (exits (Γ := [])) (term false) (term true) (LTyR.arr Loc keyed φ).ex) := by
  apply SchedulerRecords.ex (normal false) (normal true) (check _)
  change Proven (.eqLab (exits (Γ := [])).wk (term false).wk (term true).wk (.arr Loc keyed φ))
  rw [term_wk, term_wk]
  have e := cut keyed true φ
  exact e.1.transLab e.2

/-- The heap is the same and the caller's argument is the same.
Changing only the logical key changes the cut's ghost predicate. -/
theorem needs_key : Heap.single 9 (.num 0) ∈ keyed.sat (((), 9), 6) ∧
    Heap.single 9 (.num 0) ∉ keyed.sat (((), 8), 6) := by
  constructor
  · exact .inl rfl
  · rintro (h | h) <;>
      have e := congrArg (fun p : Heap ℕ => p.val 9) h <;> simp [Heap.single_val] at e

theorem tags_differ (n : ℕ) (φ : Fx) :
    ¬ AgreeLab (realize I (send false)) (realize I (send true)) (inputs n φ) := by
  intro d
  let w := Heap.single 9 (.num n)
  have e := d () 6 w ⟨9, rfl⟩ _ w (SepAlg.join_emp w)
  dsimp [send, realize, RTm.den, bit] at e
  simp only [Model.val, Machine.out_ret] at e
  have h := Option.some.inj (Set.singleton_injective (Option.some.inj e))
  have j := (Nom.Res.eq_of_mk_eq_mk_empty h).1
  cases (Prod.mk.inj (Prod.mk.inj j).1).1

end SSA.SchedulerRecords.Example.Proofs
