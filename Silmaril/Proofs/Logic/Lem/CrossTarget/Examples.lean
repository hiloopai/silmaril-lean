module

public import Silmaril.Logic.Lem.CrossTarget.Examples.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

namespace Silmaril.Logic.Lem.CrossTarget.Examples.Proofs
open scoped Shallow

private def h : Standard.Linked .hol sources := lem_standard% parsed .hol
private def i : Standard.Linked .isabelle sources := lem_standard% parsed .isabelle
private def cert := Shallow.success (compare h i true) (by decide +kernel)

public theorem linked : ∃ d, linkSources sources true = .ok d ∧
    observations d.hol = [(["Branch", "probe"], true), (["Branch", "stable"], true)] ∧
    observations d.isa = [(["Branch", "probe"], false), (["Branch", "stable"], true)] := by
  have hh : Standard.linkSources .hol sources = .ok h := parsed.standard_ok _
  have hi : Standard.linkSources .isabelle sources = .ok i := parsed.standard_ok _
  refine ⟨⟨h, i, cert.val.down⟩, ?_, by lem_rfl, by lem_rfl⟩
  unfold linkSources
  rw [hh, hi]
  simp only [Except.mapError, bind, Except.bind, cert.property]

end Silmaril.Logic.Lem.CrossTarget.Examples.Proofs
