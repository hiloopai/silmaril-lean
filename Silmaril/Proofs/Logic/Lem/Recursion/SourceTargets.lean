module

public import Silmaril.Logic.Lem.Recursion.Source.Targets.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Source.Proofs

theorem groupRealized {s t span ts bs p before after}
    (d : GroupDeclares t before s ⟨span, .value (.recursive ts bs)⟩ p after)
    (std : Standard before) : GroupRealized s bs after := by
  obtain ⟨w, _, _, h, g, rfl, eq, _, _, _, rows, total, ha⟩ := d
  cases eq
  let _ := w.types
  have v := g.extend_valid w.runtime total
  exact ⟨w, h, g, std, rows, g.extend w.runtime total, ha, rfl,
    (ToHOL.Recursive.equations_iff g _).mpr v, (g.isabelle_iff _).mpr v,
    fun _ _ _ _ sep inj => v.hol4_realize sep inj⟩

theorem curriedRealized {s t span ts bs p before after}
    (d : Spine.Declares t before s ⟨span, .value (.recursive ts bs)⟩ p after)
    (std : Standard before) : Spine.Realized s bs after := by
  obtain ⟨w, _, b, o, u, rfl, eq, _, _, cert, ok, ha⟩ := d
  cases eq
  let _ := w.types
  have valid : o.arms.Valid (o.world u).runtime := (ok _ _ std.1 std.2 _).mpr rfl
  exact ⟨w, b, o, u, rfl, ha, o.forms u, cert, ok, valid,
    (o.arms.targets_iff w.lists (o.world u).runtime std.2).mpr valid⟩

end Silmaril.Logic.Lem.Recursion.Source.Proofs
