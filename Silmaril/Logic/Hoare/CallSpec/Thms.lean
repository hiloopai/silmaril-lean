module

public import Silmaril.Logic.Hoare.CallSpec.Defs
public import Silmaril.Logic.Hoare.Implementation.Rules
public import Silmaril.Semantics.CallSpec.Thms

/-! # Function contracts in the existing typed and selected Hoare logics -/

public section

namespace Silmaril.Logic.Hoare.CallSpec

open Typed Implementation Semantics.CallSpec

/-- Exact even when the result contains a hidden logical reply or an event list. -/
theorem total_iff {A B : Type*} (s : Spec A B) (f : A → B) :
    TotalCorrectness execution.logic {a | s.pre a} f s.post ↔ s.Holds f := by
  rw [Execution.total_iff]
  simp only [execution, Fragment.Behavior.total, Fragment.Behavior.all_done]
  rfl

/-- Applies to any indexed syntax with a functional interpretation. -/
theorem selected_iff {P : Program} (pick : Selection P functions) {i o}
    (c : P.Code i o) (s : Spec (pick.input i) (pick.output o)) :
    TotalCorrectness (pick.logic execution.logic) {a | s.pre a} c s.post ↔
      s.Holds (pick.code c) :=
  total_iff s (pick.code c)

end Silmaril.Logic.Hoare.CallSpec
