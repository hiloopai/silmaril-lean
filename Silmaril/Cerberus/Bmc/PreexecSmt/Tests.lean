module

import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

namespace Silmaril.Cerberus.Bmc.PreexecSmt.Tests

open Cat ConcreteRC11 Preexec PreexecCat

-- Non-dense source IDs and a genuinely valuation-dependent read guard.
private def p : Preexecution Bool :=
  { initialActions := []
    actions := [⟨41, .pos, fun _ => true, "write"⟩, ⟨92, .pos, id, "read"⟩]
    po := []
    asw := []
    addr := []
    data := []
    ctrl := [] }

private def m : Metadata p where
  event i := if i.val = 0 then ⟨.ordinary 6, .store .na⟩ else ⟨.ordinary 5, .load .na⟩
  sameLoc _ _ := true
  value := ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => true⟩

private def choices : WitnessSmt.Choices (ids p).length :=
  ⟨fun _ => ⟨0, by decide⟩, fun i => i.val + 1⟩

example : (m.script true).Sat := by
  apply (script_sat_iff m true rfl false).mpr
  exact ⟨choices, _, rfl, rfl⟩

private theorem model_holds : (m.script true).Holds (WitnessSmt.encode choices) := by
  apply (WitnessSmt.script_holds_iff (m.fixed true) (WitnessSmt.encode_wellTyped choices)
    (WitnessSmt.encode_represents choices)).mpr
  exact ⟨rfl, [true, true, true, true, true], rfl, rfl⟩

-- Decode the SMT model before passing it to extraction. It produces both the
-- original-ID RF edge and a UB report, without preventing an execution view.
example : ∃ (hr : @WitnessSmt.InRange (ids p).length (WitnessSmt.encode choices))
    (view : GenericExtraction.ExecutionView),
    GenericExtraction.extract p true (m.candidate (WitnessSmt.decode (WitnessSmt.encode choices) hr)) false =
      .ok (.execution view) ∧ view.witness.rf = [(41, 92)] ∧
      view.ub = [("race", [(41, 92), (92, 41)])] ∧ view.raceFree = false := by
  obtain ⟨hr, view, _, he⟩ := extract_decoded m true rfl false model_holds
  refine ⟨hr, view, he, ?_⟩
  rw [show WitnessSmt.decode (WitnessSmt.encode choices) hr = choices from WitnessSmt.decode_encode choices] at he
  cases he
  exact ⟨rfl, rfl, rfl⟩

-- Reuse the checked encode/decode example above, now computing the report's
-- guard and race cells as terms of that model, not manually supplied bits.
example : GenericExtraction.ModelUB.ubView (GenericExtraction.extract p true (m.candidate choices) false) =
    some ([("race", [(41, 92), (92, 41)])], false) := by
  obtain ⟨hr, h⟩ := DecodedUB.extract_of_holds m true rfl false model_holds
  dsimp only at h
  rw [show WitnessSmt.decode (WitnessSmt.encode choices) hr = choices from WitnessSmt.decode_encode choices] at h
  have edges_eq : GenericExtraction.ModelUB.edges p (m.candidate choices) false
      (DecodedUB.readout (m.fixed true) (WitnessSmt.encode choices)) = [(41, 92), (92, 41)] := by
    have ha := DecodedUB.agrees m true false (WitnessSmt.encode_represents choices)
    simp only [GenericExtraction.ModelUB.edges, ha.guard, ha.race]
    decide
  rw [edges_eq] at h
  exact h

end Silmaril.Cerberus.Bmc.PreexecSmt.Tests
