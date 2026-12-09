module

public import Silmaril.Languages.Python.Symbolic.LivePull.Defs

public section
namespace Silmaril.Languages.Python.Symbolic.LivePull.Proofs
open Core.Closure Machine.LivePull Semantics.SOS

theorem sound {judgment : Judgment} (derived : Derives rules judgment) : Meaning judgment := by
  induction derived with
  | @apply rule member premises ih =>
    cases member with
    | cursor recognized => exact recognized
    | advance advanced => exact advanced
    | heapWrite written => exact written
    | frameWrite defined => exact defined
    | @pull heap reached frame residual active cursor value next suspended waiting =>
      exact .pull suspended waiting
        (ih (.cursor heap active.iterator cursor) (by simp))
        (ih (.advance cursor value next) (by simp))
        (ih (.heapWrite heap active.iterator next reached) (by simp))
        (ih (.frameWrite (continuation frame active) active.target value residual) (by simp))

theorem complete {before after : Memory} {reply : Generator.Reply}
    (step : Machine.LivePull.Step before reply after) : Derives rules (.step before reply after) := by
  cases step with
  | @pull heap reached frame residual active cursor next value suspended waiting recognized advanced written defined =>
    refine Derives.apply (r := (⟨[Judgment.cursor heap active.iterator cursor,
      .advance cursor value next, .heapWrite heap active.iterator next reached,
      .frameWrite (continuation frame active) active.target value residual],
      .step ⟨heap, frame⟩ (.value (.int value)) ⟨reached, residual⟩⟩ : Rule Judgment)) ?_ ?_
    · exact Instance.pull suspended waiting
    · intro judgment member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact Derives.apply (r := ⟨[], _⟩) (Instance.cursor recognized) (by simp)
      · exact Derives.apply (r := ⟨[], _⟩) (Instance.advance advanced) (by simp)
      · exact Derives.apply (r := ⟨[], _⟩) (Instance.heapWrite written) (by simp)
      · exact Derives.apply (r := ⟨[], _⟩) (Instance.frameWrite defined) (by simp)

theorem step_iff_derivation (before after : Memory) (reply : Generator.Reply) :
    Machine.LivePull.Step before reply after ↔ Derives rules (.step before reply after) := ⟨complete, sound⟩

theorem undefined_not_step {heap reached : Heap} {frame residual : Generator.Frame}
    {active : Generator.Loop} {value : Int} {fault : Generator.Fault}
    (suspended : frame.loop = some active)
    (undefined : (continuation frame active).write active.target (.int value) = .error fault) :
    ¬ Machine.LivePull.Step ⟨heap, frame⟩ (.value (.int value)) ⟨reached, residual⟩ := by
  intro step
  cases step with
  | pull suspended' _ _ _ _ defined =>
    have same := Option.some.inj (suspended.symm.trans suspended')
    cases same
    rw [undefined] at defined
    cases defined

/-- All state outside the selected heap cell is retained by the real write. -/
theorem heap_delta {heap reached : Heap} {address : Nat} {next : Iterator.RangeCursor}
    (written : heap.write ⟨address⟩ (.rangeState .iterator next) = some reached) :
    reached.next = heap.next ∧ reached.globalWrites = heap.globalWrites ∧
      reached.keywordOwners = heap.keywordOwners ∧
      reached.contents address = some (.rangeState .iterator next) ∧
      ∀ other, other ≠ address → reached.contents other = heap.contents other := by
  unfold Heap.write at written
  split at written
  · cases Option.some.inj written
    simp only [ite_true, true_and]
    intro other different
    exact ite_eq_right different
  · cases written

end Silmaril.Languages.Python.Symbolic.LivePull.Proofs
