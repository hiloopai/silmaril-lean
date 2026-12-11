module

public import tests.lem.library.collections.MapReplay
import all tests.lem.library.collections.MapReplay
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Thms
meta import Lean.Util.CollectAxioms

/-! # Both lowerings of the original eight assertions, with reduced imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Tests.Maps
open Library.Collections.Client.Schemas.Maps Lowering
open scoped Shallow
set_option maxRecDepth 150000
set_option maxHeartbeats 6000000
set_option Elab.async false
noncomputable section
variable (isa : Bool)
attribute [local irreducible] linked

theorem ready : (linked isa).prepared.collections?.isSome := by cases isa <;> lem_rfl
theorem definitions : (definitions? (linked isa) (linked_ok isa) (ready isa)).isSome := by cases isa <;> lem_rfl
theorem directives : printers (linked isa) := by cases isa <;> lem_rfl

def paired? := Lowering.pair? (linked isa) (ready isa)
  ((definitions? (linked isa) (linked_ok isa) (ready isa)).get (definitions isa))

/-- Independently specified target operands, including both polarities.
The source checker never consults these proposals. -/
def expected : List (Elaboration.Key × Test) := [
  (["Map", "any_0"], ⟨.any, false, false, false, true⟩),
  (["Map", "any_1"], ⟨.any, true, false, false, false⟩),
  (["Map", "any_2"], ⟨.any, false, true, false, true⟩),
  (["Map", "any_3"], ⟨.any, true, true, true, true⟩),
  (["Map", "all_0"], ⟨.all, false, false, true, true⟩),
  (["Map", "all_1"], ⟨.all, true, false, true, false⟩),
  (["Map", "all_2"], ⟨.all, false, true, false, false⟩),
  (["Map", "all_3"], ⟨.all, true, true, false, true⟩)]

theorem operands :
    expected.map (fun row => (paired? isa row.1).map (·.test)) = expected.map (fun row => some row.2) := by
  cases isa <;> lem_rfl

theorem results_match : expected.map (fun row => (row.1, row.2.result .corrected)) = rows := by decide +kernel
theorem entrywise : expected.all (fun row => row.2.result .entrywise) := by decide +kernel

theorem paired (row : Elaboration.Key × Bool) (h : row ∈ rows) :
    ∃ a : Paired (linked isa) (ready isa) row.1,
      a.test.result .corrected = row.2 ∧ a.test.result .entrywise = true := by
  rw [← results_match] at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  obtain ⟨a, _, e⟩ := Option.map_eq_some_iff.mp (List.map_eq_map_iff.mp (operands isa) j hj)
  exact ⟨a, congrArg (·.result .corrected) e, e ▸ List.all_eq_true.mp entrywise j hj⟩

/-- Both signs occur among the *same* named source goals. For each
negative row, separation discharges the pointwise premise of no_map. -/
theorem discrepant (k : Elaboration.Key) (h : (k, false) ∈ rows) :
    ∃ a : Paired (linked isa) (ready isa) k, a.test.result .entrywise ≠ a.test.result .corrected := by
  obtain ⟨a, hn, hp⟩ := paired isa _ h
  exact ⟨a, by simp [hp, hn]⟩

open Native in
/-- Reject the other operator even on a row whose two truth values coincide. -/
theorem readback (q : Quant) :
    let good := lower instanceNB isa .corrected q
    let bare := lower instanceNB isa .entrywise q
    (read? good good.erase).isSome ∧ (read? bare bare.erase).isSome ∧ (read? good bare.erase).isNone := by
  cases isa <;> cases q <;> decide +kernel

run_elab do
  for name in [``definitions, ``directives, ``operands, ``paired, ``discrepant, ``readback, ``Native.faithful,
      ``Native.hol4_lower, ``Native.isa_lower, ``Native.fevery, ``Native.replacement_iff, ``Native.available,
      ``Native.consistent, ``Native.aligned_of_closed, ``Native.isa_expanded,
      ``Paired.hol4_no_map, ``Paired.isa_no_map, ``Paired.corridor, ``Paired.hol4_separates, ``Paired.isa_separates, ``Paired.no_map] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {name}"

end
end Silmaril.Logic.Lem.Tests.Maps
