module

public import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringElems.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesElems

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Functions.Builtins.BytesElems (Collects listItems cursor Displays render)

theorem collects_iff (payload : Array UInt8) (out : Except Error (List Value)) :
    Collects payload out ↔ listItems payload = out := by
  have profile : listItems payload = if payload.size ≤ sequenceSizeLimit then
      .ok (payload.toList.map fun octet => .scalar (.int octet.toNat)) else .error (.sequenceSizeLimit payload.size) := by
    unfold listItems checkSequenceSize cursor
    rw [byteOrdinalsSuffix_exact, List.drop_zero]
    split <;> rfl
  rw [profile]
  constructor
  · intro h
    cases h with
    | rows h => exact ite_eq_left h
    | limit h => exact ite_eq_right (Nat.not_le.mpr h)
  · split
    · intro h; cases h; exact .rows (by assumption)
    · intro h; cases h; exact .limit (Nat.lt_of_not_ge (by assumption))

theorem displays_iff (payload : Array UInt8) (out : Except Error Value) :
    Displays payload out ↔ render payload = out := by
  unfold render checkSequenceSize
  dsimp only
  constructor
  · intro h
    cases h with
    | rendered fits => rw [ite_eq_left fits]; rfl
    | limit exceeds => rw [ite_eq_right (Nat.not_le.mpr exceeds)]; rfl
  · split
    · intro eq; exact eq ▸ Displays.rendered (by assumption)
    · intro eq; exact eq ▸ Displays.limit (Nat.lt_of_not_ge (by assumption))

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesElems
