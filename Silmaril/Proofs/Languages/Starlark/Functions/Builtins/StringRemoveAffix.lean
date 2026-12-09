module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRemoveAffix.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringAffix
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringPartition
import Init.Data.List.Nat.Sublist

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem prefix_occurs {window candidate : ByteArray}
    (matched : candidate.data.toList <+: window.data.toList) :
    ByteOccurrence window candidate 0 :=
  ⟨by simpa [ByteArray.size_data] using matched.length_le, by simpa using matched⟩

private theorem suffix_occurs {window candidate : ByteArray}
    (matched : candidate.data.toList <:+ window.data.toList) :
    ByteOccurrence window candidate (window.size - candidate.size) := by
  have fits : candidate.size ≤ window.size := by simpa [ByteArray.size_data] using matched.length_le
  have dropped : candidate.data.toList = window.data.toList.drop (window.size - candidate.size) := by
    simpa [ByteArray.size_data] using List.suffix_iff_eq_drop.mp matched
  exact ⟨by omega, by rw [dropped]; exact List.prefix_rfl⟩

theorem affixRemainder_valid {kind : StringAffix} {receiver affix : String}
    (nonempty : affix ≠ "")
    (matched : AffixTests kind receiver.toUTF8.data.toList affix.toUTF8.data.toList true) :
    (affixRemainder kind receiver.toUTF8 affix.toUTF8.size).IsValidUTF8 := by
  have relation := matched.mp rfl
  cases kind
  · have cut := (partitionMatch_boundaries nonempty (prefix_occurs relation)).2
    simpa [affixRemainder] using cut.isValidUTF8_extract_utf8ByteSize
  · have cut := (partitionMatch_boundaries nonempty (suffix_occurs relation)).1
    simpa [affixRemainder] using cut.isValidUTF8_extract_zero

private theorem removal_eq {state : State} {kind : StringAffix} {receiver : String} {affix : Value}
    {out : Outcome Value} (ran : StringAffixRemovals state kind receiver affix out) :
    stringRemoveAffixAt kind receiver affix state = out := by
  cases ran with
  | wrongType invalid =>
    cases affix <;> first | exact (invalid _ rfl).elim | rfl
  | empty => rfl
  | miss nonempty absent =>
    simp only [stringRemoveAffixAt, stringRemoveAffixQuery, ite_eq_right nonempty,
      (affixTests_iff_affixTest ..).mp absent, Bool.false_eq_true, ite_false]
    rfl
  | removed nonempty matched encoded =>
    change _ = affixRemainder kind receiver.toUTF8 _ at encoded
    simp only [stringRemoveAffixAt, stringRemoveAffixQuery, ite_eq_right nonempty,
      (affixTests_iff_affixTest ..).mp matched, ite_true, decodeString, fromUTF8?_of_encoding encoded]
    rfl

private theorem removal_total (state : State) (kind : StringAffix) (receiver : String) (affix : Value) :
    ∃ out, StringAffixRemovals state kind receiver affix out := by
  cases affix with
  | string affix =>
    by_cases empty : affix = ""
    · subst affix
      exact ⟨_, .empty⟩
    · cases tested : affixTest kind receiver.toUTF8.data.toList affix.toUTF8.data.toList with
      | false => exact ⟨_, .miss empty ((affixTests_iff_affixTest ..).mpr tested)⟩
      | true =>
        have matched := (affixTests_iff_affixTest ..).mpr tested
        let result := String.fromUTF8 _ (affixRemainder_valid empty matched)
        exact ⟨.ok (.string result) state, .removed empty matched rfl⟩
  | _ => exact ⟨_, .wrongType (by intro _ eq; cases eq)⟩

theorem stringAffixRemovals_iff_stringRemoveAffixAt (state : State) (kind : StringAffix)
    (receiver : String) (affix : Value) (out : Outcome Value) :
    StringAffixRemovals state kind receiver affix out ↔
      stringRemoveAffixAt kind receiver affix state = out := by
  constructor
  · exact removal_eq
  · intro eq
    obtain ⟨_, ran⟩ := removal_total state kind receiver affix
    exact ((removal_eq ran).symm.trans eq) ▸ ran

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
