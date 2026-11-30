module

public import Silmaril.Formats.Dasl.CallComponent.Defs

public section

namespace Silmaril.Proofs.Formats.Dasl.CallComponent

open Silmaril.Formats.Dasl Silmaril.Formats.Dasl.CallComponent
open Silmaril.Semantics.CallComponent

theorem readChecked_spec {expected : String} {g : Graph String String String}
    {value : Value} {d : Document} :
    readChecked expected g value = some d ↔
      codec.decode? value = some d ∧ d.graphId = expected ∧ g.Valid ∧ d.component.Valid g := by
  unfold readChecked
  cases parsed : codec.decode? value with
  | none => simp
  | some found =>
    change (if found.graphId = expected ∧ g.Valid ∧ found.component.Valid g then some found else none)
      = some d ↔ some found = some d ∧ _
    simp only [Option.some.injEq]
    split
    · next valid =>
      simp only [Option.some.injEq]
      exact ⟨fun h => ⟨h, h ▸ valid⟩, And.left⟩
    · next invalid =>
      constructor
      · intro h
        cases h
      · rintro ⟨rfl, valid⟩
        exact (invalid valid).elim

end Silmaril.Proofs.Formats.Dasl.CallComponent
