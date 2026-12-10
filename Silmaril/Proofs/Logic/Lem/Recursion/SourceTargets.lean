module

public import Silmaril.Logic.Lem.Recursion.Source.Targets.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Source.Proofs

theorem realized {s t span ts bs p before after}
    (d : Declares t before s ⟨span, .value (.recursive ts bs)⟩ p after)
    (std : Standard before) : Realized s bs after := by
  obtain ⟨w, _, _, h, g, rfl, eq, _, _, _, rows, total, ha⟩ := d
  cases eq
  let _ := w.types
  have v := g.extend_valid w.runtime total
  exact ⟨w, h, g, std, rows, g.extend w.runtime total, ha, rfl,
    (ToHOL.Recursive.equations_iff g _).mpr v, (g.isabelle_iff _).mpr v,
    fun _ _ _ _ sep inj => v.hol4_realize sep inj⟩

end Silmaril.Logic.Lem.Recursion.Source.Proofs
