module

import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Readout.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Readout.Tests

open Cat ConcreteRC11 Preexec PreexecCat GenericExtraction.ModelUB

-- The two-action fixture of `PreexecSmt.Tests`: write 41, read 92 guarded by the valuation.
private def p : Preexecution Bool :=
  { initialActions := []
    actions := [⟨41, .pos, fun _ => true, "write"⟩, ⟨92, .pos, id, "read"⟩]
    po := [], asw := [], addr := [], data := [], ctrl := [] }

private def m : Metadata p where
  event i := if i.val = 0 then ⟨.ordinary 6, .store .na⟩ else ⟨.ordinary 5, .load .na⟩
  sameLoc _ _ := true
  value := ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => true⟩

private def choices : WitnessSmt.Choices (ids p).length :=
  ⟨fun _ => ⟨0, by decide⟩, fun i => i.val + 1⟩

private abbrev ρ := WitnessSmt.encode choices

private theorem holds (v : Bool) : (m.script v).Holds ρ := by
  apply (WitnessSmt.script_holds_iff (m.fixed v) (WitnessSmt.encode_wellTyped choices)
    (WitnessSmt.encode_represents choices)).mpr
  cases v <;> exact ⟨rfl, [true, true, true, true, true], rfl, rfl⟩

-- One model satisfies the union through *both* listed valuations: the script has
-- no cell recording which valuation was taken.
example : (script m [true, false]).Holds ρ := (holds_iff m _ ρ).mpr ⟨true, by simp, holds true⟩

private theorem view (v : Bool) :
    ubView (GenericExtraction.extract p v (m.candidate choices) false) =
      some ([("race", edges p (m.candidate choices) false (DecodedUB.readout (m.fixed v) ρ))],
        (edges p (m.candidate choices) false (DecodedUB.readout (m.fixed v) ρ)).isEmpty) := by
  obtain ⟨hr, h⟩ := DecodedUB.extract_of_holds m v rfl false (holds v)
  rwa [show WitnessSmt.decode ρ hr = choices from WitnessSmt.decode_encode choices] at h

private theorem edges_at (v : Bool) :
    edges p (m.candidate choices) false (DecodedUB.readout (m.fixed v) ρ) =
      if v then [(41, 92), (92, 41)] else [] := by
  have ha := DecodedUB.agrees m v false (WitnessSmt.encode_represents choices)
  simp only [edges, ha.guard, ha.race]
  cases v <;> decide

-- The same model yields different race projections at the two valuations it
-- satisfies, so the projection is a function of (model, chosen valuation),
-- not of the model alone.
example : ubView (GenericExtraction.extract p true (m.candidate choices) false) =
    some ([("race", [(41, 92), (92, 41)])], false) := by
  rw [view, edges_at]; rfl

example : ubView (GenericExtraction.extract p false (m.candidate choices) false) =
    some ([("race", [])], true) := by
  rw [view, edges_at]; rfl

-- The composition theorem on the union: some listed valuation, same-model choices,
-- a consistent checked report, and the race projection of that model's readout.
example : ∃ v ∈ [true, false], ∃ hr : @WitnessSmt.InRange (ids p).length ρ,
    ∃ r, ConcreteRC11.run p v (m.candidate (WitnessSmt.decode ρ hr)) false = .ok (.checked r) ∧
      r.consistent = true := by
  obtain ⟨v, hv, -, hr, -, -, hc, -⟩ :=
    extract_of_holds m [true, false] rfl false ((holds_iff m _ ρ).mpr ⟨true, by simp, holds true⟩)
  exact ⟨v, hv, hr, hc⟩

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Readout.Tests
