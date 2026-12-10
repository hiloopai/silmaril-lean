module

public import Silmaril.Logic.Lem.Standard.Examples.Defs
public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.Standard.Examples

/-! # From a named source file to HOL4 and Isabelle/HOL -/

public section
namespace Silmaril.Logic.Lem.Standard.Examples

theorem linked : ∃ d, linkSources .hol sources = .ok d ∧
    (d.development.claims.map fun c => (c.key, c.run)) = [(["Test", "hit"], true)] :=
  Proofs.linked

theorem both_targets : ∃ d, linkSources .hol sources = .ok d ∧
    ∃ p, Development.named d.development ["Test", "hit"] = some p ∧
      (∀ V, ((Development.hol4 V).I.obj d.signature).Entails ∅ (HOL4.FromLem.Family.sentence V p)) ∧
      (Development.isabelle.I.obj d.signature).Entails ∅ (ToIsabelle.translate p) := by
  obtain ⟨d, ok, h⟩ := linked
  obtain ⟨p, found, _, hol, isa⟩ := d.named_targets (key := ["Test", "hit"]) (b := true) (by rw [h]; rfl)
  exact ⟨d, ok, p, found, fun V => (hol V).mpr rfl, isa.mpr rfl⟩

end Silmaril.Logic.Lem.Standard.Examples
