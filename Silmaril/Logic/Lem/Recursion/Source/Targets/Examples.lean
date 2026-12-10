module

public import Silmaril.Logic.Lem.Recursion.Source.Examples.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Targets.Thms

/-! # Target interpretations at the declaration in the parsed list example -/

public section

namespace Silmaril.Logic.Lem.Recursion.Source.Examples

/-- The generated equations have models even though the source assertion
is false. The reduct is taken from the very same linked development. -/
theorem linked_targets :
    ∃ d, linked = .ok d ∧ ∃ ts bs, Elaboration.InSources d.inputs ["All"] (.value (.recursive ts bs)) ∧
      ∃ (s : Elaboration.Scope) (v : Elaboration.World) (f : Elaboration.Extension v d.development.world),
        s.path = ["All"] ∧ Realized s bs {v.frame with
          runtime := @Core.Model.reduct v.types _ _ f.hom (d.development.world.runtimeAt f.types_eq)} := by
  obtain ⟨d, ok, ⟨ts, bs, ho, ht⟩, _⟩ := verified
  obtain ⟨s, _, _, _, v, f, hp, st, hd⟩ := declared d.development ho ht
  exact ⟨d, ok, ts, bs, ho, s, v, f, hp, hd.realized st⟩

end Silmaril.Logic.Lem.Recursion.Source.Examples
