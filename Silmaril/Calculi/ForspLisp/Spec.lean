module

public import Silmaril.Calculi.Forsp.Spec
public import Silmaril.Calculi.ForspLisp.Program

/-! # Observation and profile relations -/

@[expose] public section
namespace Silmaril.Calculi.ForspLisp

/-- Extension can add names but must preserve the behavior of existing names. -/
def Extends (p q : Profile) : Prop :=
  ∀ name op, p name = some op → q name = some op

namespace Host

/-- A complete core execution, abstracting from cost and final host bindings.
Guest errors and suspended states are observable data on the same footing as values. -/
def Observes (p : Profile) (c : Config) (s : State) : Prop :=
  ∃ i ρ, Forsp.Runs rules (Forsp.graph (handler p)) i c
    (.done ⟨ρ, [.data (.state s)], ()⟩)

/-- Full result of the fixed program, including the binding left by `$self`. -/
def output (s : State) : Result :=
  .done ⟨(.self, .closure body bindings) :: bindings, [.data (.state s)], ()⟩

end Host
end Silmaril.Calculi.ForspLisp
