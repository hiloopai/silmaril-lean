module

public import Silmaril.Logic.Isabelle.Institution.AxiomLattice.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Institution

open Silmaril.Logic.Isabelle Silmaril.Logic.HOLLight
open Silmaril.Logic.Institution.Metatheory (HolSig)

/-- Implication introduction has a different formula tree from either test. -/
theorem axioms_not_subset_tests (S : HolSig) :
    ¬ HOL.axioms.obj S ⊆ HOL.judgmentTests.obj S := by
  intro h
  let p : Pure.Sentence S :=
    ⟨.imp (.imp (.trueprop Tm.truth) (.trueprop Tm.truth)) (.trueprop (Tm.imp Tm.truth Tm.truth)),
      ⟨HasType.truth, HasType.truth⟩, HasType.truth.imp HasType.truth⟩
  have hp : p ∈ HOL.judgmentTests.obj S := h (HOL.Rule.impI _ _)
  rcases hp with he | he <;> cases congrArg Subtype.val he

end Silmaril.Proofs.Logic.Isabelle.Institution
