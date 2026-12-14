module

public import Silmaril.Calculi.Forth.TypedInstitution.Premonoidal.Machine
public import Silmaril.Calculi.Forth.TypedInstitution.Examples.Thms
public import Silmaril.Calculi.Forth.Premonoidal.Examples.Thms

/-! The public one-word language, realized by prefix-only duplication. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Examples

open Categorical

noncomputable def linkedPrefix : Model small (Target.sig (T := Typed.Examples.Kind) (m := Id)) :=
  ofDialect linked Premonoidal.Examples.duplicate Premonoidal.Examples.duplicate_models

theorem prefix_legal : linkedPrefix.Sat (Target.categorical graph) (equation.expand small_expandable) := by
  exact (machine_iff linked _ Premonoidal.Examples.duplicate_models _).mpr legal

theorem prefix_legal_frame (s : Typed.Shape Typed.Examples.Kind) :
    linkedPrefix.Sat (Target.categorical graph)
      ⟨_, _, .eq (((dup.seq chooseSeven).expand small_expandable).frame s)
        ((pushSeven.expand small_expandable).frame s)⟩ :=
  graph_frame prefix_legal s

end Silmaril.Calculi.Forth.TypedInstitution.Examples
