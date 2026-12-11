module
import Silmaril.Logic.Lem.Elaboration.Grammar.Thms
import Silmaril.Logic.Lem.Elaboration.Examples.Thms
meta import Lean.Util.CollectAxioms

/-! # Numbered syntax on the same linked files as shallow computation and HOL transfer -/

namespace Silmaril.Logic.Lem.Elaboration
open Surface.Parser.Certificate

private theorem linked : ∃ d, linkSources .hol Examples.sources = .ok d ∧
    List.Forall₂ (Selected grammar) Examples.sources d.inputs ∧ Examples.Assertions d := by
  obtain ⟨d,h,a⟩ := Examples.verified
  exact ⟨d,h,d.numbered,a⟩

run_elab do
  for n in [``parseSources_numbered_iff, ``parseSources_recorded_iff, ``SourceDevelopment.numbered,
      ``SourceDevelopmentWith.numbered, ``linked] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Elaboration
