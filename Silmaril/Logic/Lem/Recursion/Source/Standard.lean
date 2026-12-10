module

public import Silmaril.Logic.Lem.Recursion.Source.Targets.Thms
public import Silmaril.Logic.Lem.Standard.Thms

/-! # Recursive equations of the standard source linker -/

public section

namespace Silmaril.Logic.Lem.Recursion.Source

/-- Every selected group in the actual parse has source and target
witnesses at its lexical path. The interpretation is the reduct of
the final runtime. Curried arms retain the prepared expression rules. -/
theorem standard_targets {t ss} (d : Lem.Standard.Linked t ss) {path ts bs}
    (src : Elaboration.InSources d.source.inputs path (.value (.recursive ts bs)))
    (on : Elaboration.selected t ts = true) :
    ∃ (s : Elaboration.Scope) (w v : Elaboration.World) (f : Elaboration.Extension v d.development.world),
      s.path = path ∧ w.rules = some d.prepared.rules ∧ Standard w.frame ∧
      (GroupRealized s bs f.reductFrame ∨ Spine.RealizedAt w s bs f.reductFrame) := by
  obtain ⟨s, _, _, w, v, f, hp, hr, st, hd⟩ :=
    declaredIn d.development (d.prepared.governsRecursion ts bs) src on
  exact ⟨s, w, v, f, hp, hr, st, hd.realizedAt st⟩

end Silmaril.Logic.Lem.Recursion.Source
