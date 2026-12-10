module

public import Silmaril.Logic.Lem.CrossTarget.Examples.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

namespace Silmaril.Logic.Lem.CrossTarget.Examples.Proofs
open scoped Shallow

private def h : Standard.Linked .hol sources := lem_standard% parsed .hol
private def i : Standard.Linked .isabelle sources := lem_standard% parsed .isabelle
private def cert := Shallow.success (compare h i true) (by decide +kernel)

private def both : Linked sources true := ⟨h, i, cert.val.down⟩

private theorem both_ok : linkSources sources true = .ok both := by
  have hh : Standard.linkSources .hol sources = .ok h := parsed.standard_ok _
  have hi : Standard.linkSources .isabelle sources = .ok i := parsed.standard_ok _
  unfold linkSources both
  rw [hh, hi]
  simp only [Except.mapError, bind, Except.bind, cert.property]

public theorem linked : ∃ d, linkSources sources true = .ok d ∧
    observations d.hol = [(["Branch", "probe"], true), (["Branch", "stable"], true)] ∧
    observations d.isa = [(["Branch", "probe"], false), (["Branch", "stable"], true)] :=
  ⟨both, both_ok, by lem_rfl, by lem_rfl⟩

private def holFlag := lem_export% both.hol.development ["Branch", "flag"] ⟨0, .bool⟩
private def isaFlag := lem_export% both.isa.development ["Branch", "flag"] ⟨0, .bool⟩

public theorem flag : ∃ d, linkSources sources true = .ok d ∧
    ∃ (h : Shallow.Value d.hol.development ["Branch", "flag"] ⟨0, .bool⟩)
      (i : Shallow.Value d.isa.development ["Branch", "flag"] ⟨0, .bool⟩),
      h.key = ["Branch", "flag"] ∧ i.key = h.key ∧
        h.apply Fin.elim0 = true ∧ i.apply Fin.elim0 = false := by
  refine ⟨both, both_ok, ?_⟩
  exact ⟨holFlag, isaFlag, by lem_rfl, by lem_rfl, by lem_rfl, by lem_rfl⟩

end Silmaril.Logic.Lem.CrossTarget.Examples.Proofs
