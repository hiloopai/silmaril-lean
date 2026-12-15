module

public import Silmaril.SSA.SeparationInstitution.Examples.Defs
import Silmaril.Proofs.SSA.SeparationInstitution.Counter

/-! # Counter contracts, a real lost update, and correctness under the mutex -/

public section

namespace Silmaril.SSA.SeparationInstitution.Counter

open MutexLogic

theorem exclusive_slot : heap.sep owns owns = ∅ :=
  Proofs.SSA.SeparationInstitution.Counter.exclusive_slot

theorem increment_triple (I : Bool → Set heap.carrier) :
    increment.Triple I owns (fun _ => owns) :=
  Proofs.SSA.SeparationInstitution.Counter.increment_triple I

theorem models_assumptions : ∀ s ∈ assumptions, s.Satisfies model :=
  Proofs.SSA.SeparationInstitution.Counter.models_assumptions

theorem derivation : Derives assumptions contract :=
  Proofs.SSA.SeparationInstitution.Counter.derivation

theorem locked_triple : locked.Triple (Mutex.bank heap owns) {heap.unit} (fun _ => {heap.unit}) :=
  Proofs.SSA.SeparationInstitution.Counter.locked_triple

theorem unguarded_fails : ¬ (judgment (bank slot) .emp inc .emp).Satisfies model :=
  Proofs.SSA.SeparationInstitution.Counter.unguarded_fails

theorem missing_ownership : ¬ Derives assumptions (judgment (bank slot) .emp inc .emp) :=
  fun h => unguarded_fails (h.sound model models_assumptions)

theorem implementation_contract :
    (judgment (bank slot) .emp inc .emp).map implementation = contract := by
  exact congrArg (fun i => judgment i .emp program .emp)
    (funext fun b => (bank slot b).map_id)

/-- The very same sentence holds in the reduct, where the call has a
compound implementation. -/
theorem implemented_call :
    (judgment (bank slot) .emp inc .emp).Satisfies (reduct implementation model) := by
  rw [← Sentence.satisfaction implementation model, implementation_contract]
  exact derivation.sound model models_assumptions

theorem initial (n : Nat) :
    cell n ∈ heap.sep (heap.sep {heap.unit} {heap.unit}) (Mutex.bank heap owns false) := by
  rw [heap.emp_sep, heap.emp_sep]
  exact ⟨n, rfl⟩

theorem no_fault {n : Nat} {z : locked.Config}
    (h : locked.Reaches (locked.start, false, cell n) z) : ¬ locked.fault z.1 z.2.1 z.2.2 :=
  (locked_triple.sound (initial n) h).1

/-- An interleaving in which both threads read before either writes. -/
theorem lost_update (n : Nat) :
    unlocked.Reaches (unlocked.start, false, cell n) ((.done, .done), false, cell (n + 1)) ∧
      unlocked.exits (.done, .done) () :=
  ⟨Proofs.SSA.SeparationInstitution.Counter.lost_update n, rfl, rfl⟩

/-- The initial condition is inhabited and there is a finite run to an exit. -/
theorem locked_run (n : Nat) :
    locked.Reaches (locked.start, false, cell n) ((finished, finished), false, cell (n + 2)) ∧
      locked.exits (finished, finished) () :=
  ⟨Proofs.SSA.SeparationInstitution.Counter.locked_run n, rfl, rfl⟩

/-- A stronger, counter-specific result. At every exit the counter has been
incremented twice and the mutex has been released. -/
theorem locked_exits {n : Nat} {z : locked.Config}
    (h : locked.Reaches (locked.start, false, cell n) z) (he : locked.exits z.1 ()) :
    z.2 = (false, cell (n + 2)) :=
  Proofs.SSA.SeparationInstitution.Counter.locked_exits h he

end Silmaril.SSA.SeparationInstitution.Counter
