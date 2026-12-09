module

public import Silmaril.Languages.Starlark.Lists.StringIndex.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.StringElems.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.StringIndex

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.StringIndex

private theorem bounds_sound {length index out} (ran : Bounds length index out) :
    normalizeStringIndex length index = out := by
  cases ran with
  | nonInteger notInt =>
    cases index with
    | scalar value => cases value <;> first | rfl | exact (notInt _ rfl).elim
    | _ => rfl
  | @overflow i wide =>
    simp only [normalizeStringIndex, ite_eq_right (show ¬(-2147483648 ≤ i ∧ i ≤ 2147483647) from wide)]
  | @outside i signed outside =>
    have checked : -2147483648 ≤ i ∧ i ≤ 2147483647 := signed
    have bad : ¬(0 ≤ offsetIndex length i ∧ (offsetIndex length i).toNat < length) := by
      unfold offsetIndex
      split <;> omega
    simp only [normalizeStringIndex, ite_eq_left checked, normalizeIndex, dite_eq_right bad]
  | @selected i offset signed selects =>
    have checked : -2147483648 ≤ i ∧ i ≤ 2147483647 := signed
    have shifted : offsetIndex length i = (offset.val : Int) := by
      rcases selects with ⟨positive, eq⟩ | ⟨negative, eq⟩
      · rw [offsetIndex, ite_eq_right (Int.not_lt.mpr positive)]
        exact eq
      · rw [offsetIndex, ite_eq_left negative]
        exact eq
    simp only [normalizeStringIndex, ite_eq_left checked, normalizeIndex, shifted]
    simp [offset.isLt]

private theorem int_bounds (length : Nat) (i : Int) : ∃ out, Bounds length (.scalar (.int i)) out := by
  by_cases signed : Signed i
  · by_cases outside : i < -(length : Int) ∨ (length : Int) ≤ i
    · exact ⟨_, .outside signed outside⟩
    · by_cases negative : i < 0
      · refine ⟨_, .selected (offset := ⟨((length : Int) + i).toNat, by omega⟩) signed
          (Or.inr ⟨negative, ?_⟩)⟩
        dsimp only
        omega
      · refine ⟨_, .selected (offset := ⟨i.toNat, by omega⟩) signed (Or.inl ⟨by omega, ?_⟩)⟩
        dsimp only
        omega
  · exact ⟨_, .overflow signed⟩

private theorem bounds_total (length : Nat) (index : Value) : ∃ out, Bounds length index out := by
  by_cases integer : ∃ i, index = .scalar (.int i)
  · obtain ⟨i, rfl⟩ := integer
    exact int_bounds length i
  · exact ⟨_, .nonInteger (fun i eq => integer ⟨i, eq⟩)⟩

theorem bounds_iff (length : Nat) (index : Value) (out : Except Error (Fin length)) :
    Bounds length index out ↔ normalizeStringIndex length index = out := by
  constructor
  · exact bounds_sound
  · rintro rfl
    obtain ⟨_, ran⟩ := bounds_total length index
    rw [bounds_sound ran]
    exact ran

theorem reads_iff (state : State) (bytes : Array UInt8) (index : Value) (out : Outcome Value) :
    Reads bytes index state out ↔ (fromExcept (readStringIndex bytes index) : Meaning Value) state = out := by
  constructor
  · intro ran
    cases ran with
    | invalid bounds | byte bounds => simp only [readStringIndex, bounds_sound bounds]; rfl
  · rintro rfl
    cases normalized : normalizeStringIndex bytes.size index with
    | error =>
      simp only [readStringIndex, normalized]
      exact .invalid ((bounds_iff ..).mpr normalized)
    | ok =>
      simp only [readStringIndex, normalized]
      exact .byte ((bounds_iff ..).mpr normalized)

theorem reads_bytes {state bytes index value reached} (ran : Reads bytes index state (.ok value reached)) :
    reached = state ∧ ∃ offset : Fin bytes.size, Bounds bytes.size index (.ok offset) ∧
      value.stringBytes? = some #[bytes[offset.val]'(offset.isLt)] := by
  cases ran with
  | byte bounds => exact ⟨rfl, _, bounds, Silmaril.Languages.Starlark.Functions.Builtins.ofStringBytes_observation _⟩

end Silmaril.Proofs.Languages.Starlark.Lists.StringIndex
