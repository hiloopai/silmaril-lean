module

public import Silmaril.Wasm.V1.SOS.Reflection.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Reflection
open Silmaril.Wasm.Execution.Core

example : ∃ d, Entry.Finishes .spec targetHost (entry Unit 0) d .trap := trap_run Unit 0
example : ∃ d, Entry.Finishes .spec targetHost (entry Unit 4) d .trap := trap_run Unit 4
example (vs : List Val) : ¬ ∃ d, Entry.Finishes .spec targetHost (entry Unit 4) d (.values vs) := by
  rw [result_iff]; simp
example (a : Nat) : ¬ ∃ d, Entry.Finishes .spec targetHost (entry Unit 0) d (.throw a) := by
  rw [result_iff]; simp
example : Behaviour.traps ∈ behavioursOf .spec targetHost (entry Unit 4) :=
  (behaviour_iff Unit 4 .traps (by decide)).mpr rfl
example (vs : List Val) : Behaviour.returns vs ∉ behavioursOf .spec targetHost (entry Unit 4) := by
  rw [behaviour_iff Unit 4 (.returns vs) (by simp)]; simp
example (a : Nat) : Behaviour.throws a ∉ behavioursOf .spec targetHost (entry Unit 4) := by
  rw [behaviour_iff Unit 4 (.throws a) (by simp)]; simp
example : ∃ d, Entry.Finishes .spec targetHost (entry Unit 0) d
    (Silmaril.Wasm.Execution.Runtime.Result.toCore .trap) :=
  (native_result_iff Unit 0 .trap).mpr
    ((TrapStart.instantiation_iff _ {} 0 _ _ .trap).mpr ⟨rfl, rfl, rfl⟩)
-- The same actual target run has unique entire finished state; steps need not be literal lock-step.
example {d e : Config Unit} {r : Result}
    (hd : Entry.Finishes .spec targetHost (entry Unit 4) d r)
    (he : Entry.Finishes .spec targetHost (entry Unit 4) e .trap) : d = e ∧ r = .trap :=
  finishes_unique hd he
-- Actual Core instantiation from #9991 remains available, without claiming these arbitrary
-- bridge-produced entries are definitionally the mapped entry or covered by this new inverse.
example (n : Nat) : ∃ c d, Instantiate .spec (targetHost : HostSemantics Unit)
    ({} : Silmaril.Wasm.Lime1.Execution.Store Unit).toCore (TrapStart.sourceModule n).toLime.toCore [] c ∧
    Steps .spec targetHost c d ∧ d.code = [.trap] := by
  obtain ⟨c, d, hi, hs, ho, _⟩ := Transport.core_instantiation Transport.nohost_lime (Transport.nohost_core targetHost) n
  exact ⟨c, d, hi, hs, ho⟩
-- Family restriction is substantive: a different noHost entry can immediately return values.
example : Entry.Finishes .spec targetHost (⟨{}, ⟨[], {}⟩, []⟩ : Config Unit)
    ⟨{}, ⟨[], {}⟩, []⟩ (.values []) := ⟨.refl, rfl⟩
example (s : Store Unit) (r : Result) : ¬ targetHost () s [] (.returned s r) := id
example : TrapStart.run 4 8 .invoke = (.done, .fuelLimit) := rfl
example : NopFamily.run 4 8 .invoke = (.done, .returned) := rfl

#print axioms free
#print axioms trap_run
#print axioms finishes_unique
#print axioms result_iff
#print axioms finite_observation_iff
#print axioms behaviour_iff
#print axioms behaviour_cases
#print axioms native_result_iff
end Silmaril.Wasm.V1.SOS.Reflection
