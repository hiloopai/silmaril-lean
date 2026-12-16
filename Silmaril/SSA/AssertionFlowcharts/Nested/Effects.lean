module

public import Silmaril.SSA.AssertionFlowcharts.Nested.Thms
public import Silmaril.SSA.SpawnLaws.ReadLoop.Defs

/-! An existing effect algebra for every interpretation of the signature. -/

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested

open _root_.SSA Ref AssertionCompleteness SpawnLaws

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}

theorem observation_pure (I : Model N S W) : PureEffects (observationEffects I) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => ⟨trivial, trivial⟩⟩

/-- Every model can use this same construction of its effects.
No predicate about the actions or soundness of their specifications is needed. -/
theorem observation_C3 (i : Interpretation S) (sp : Specs i.model) :
    (Partial.language S).C3 i sp (observationEffects i.model) :=
  C3 i sp (observation_pure _)

end Silmaril.SSA.AssertionFlowcharts.Nested
