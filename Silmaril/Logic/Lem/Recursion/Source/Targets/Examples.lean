module

public import Silmaril.Logic.HOL4.FromLem.Family.Source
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

open HOL4.FromLem.Family

private theorem countermodels {w : Elaboration.World} (c : Elaboration.Claim w) (hv : c.run = false) :
    ¬ family.holds ⟨w.types, w.runtime⟩ (claim supply c) ∧
    ¬ (ToIsabelle.translate c.term.close).holds (ToIsabelle.expand ⟨w.types, w.runtime⟩) := by
  rw [claim, sat_iff, ToIsabelle.satisfaction, ToIsabelle.restrict_expand]
  have bad : ¬ c.term.close.holds ⟨w.types, w.runtime⟩ := fun h => Bool.false_ne_true (hv.symm.trans (h _ _))
  exact ⟨bad, bad⟩

/-- The same closed client assertion has a countermodel in both
generated target families. No external names or proof premises are needed. -/
theorem linked_countermodels :
    ∃ d, linked = .ok d ∧ ∃ c, d.development.claim? ["All", "p"] = some c ∧
      let w := d.development.world
      ¬ family.holds ⟨w.types, w.runtime⟩ (claim supply c) ∧
      ¬ (ToIsabelle.translate c.term.close).holds (ToIsabelle.expand ⟨w.types, w.runtime⟩) := by
  obtain ⟨d, ok, _, c, hc, hv⟩ := verified
  exact ⟨d, ok, c, hc, countermodels c hv⟩

end Silmaril.Logic.Lem.Recursion.Source.Examples
