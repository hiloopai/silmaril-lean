module

public import Silmaril.Languages.Starlark.Lists.BinaryMembership.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.BinaryMembership

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.BinaryMembership

theorem search_iff (target needle : Array UInt8) : search target needle = true ↔ Factor target needle := by
  unfold search
  split
  next empty =>
    have nil : needle.toList = [] := by simpa using empty
    exact ⟨fun _ => ⟨[], target.toList, by simp [nil]⟩, fun _ => rfl⟩
  next nonempty =>
    split
    next longer =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨pre, post, h⟩
      have len : needle.toList.length ≤ target.toList.length :=
        (show needle.toList <:+: target.toList from ⟨pre, post, h.symm⟩).length_le
      simp at len
      omega
    next =>
      rw [decide_eq_true_eq]
      change (∃ pre post, pre ++ needle.toList ++ post = target.toList) ↔ Factor target needle
      exact ⟨fun ⟨pre, post, eq⟩ => ⟨pre, post, eq.symm⟩, fun ⟨pre, post, eq⟩ => ⟨pre, post, eq.symm⟩⟩

private theorem ordinal_iff (target : Array UInt8) (i : Int) (low : 0 ≤ i) (high : i < 256) :
    target.contains (UInt8.ofNat i.toNat) = true ↔ HasOrdinal target i := by
  have narrowed : (UInt8.ofNat i.toNat).toNat = i.toNat := UInt8.toNat_ofNat_of_lt' (by
    change i.toNat < 256
    omega)
  rw [Array.contains_iff_mem, ← Array.mem_toList_iff]
  constructor
  · intro member
    exact ⟨_, member, by omega⟩
  · rintro ⟨byte, member, ordinal⟩
    have eq : byte = UInt8.ofNat i.toNat := UInt8.toNat_inj.mp (by omega)
    exact eq ▸ member

private theorem contains_eq {target needle out} (ran : Contains target needle out) : contains target needle = out := by
  cases ran with
  | binary found =>
    simp only [contains, Except.ok.injEq]
    exact Bool.eq_iff_iff.mpr ((search_iff ..).trans found.symm)
  | @ordinal i flag low high found =>
    have fits : 0 ≤ i ∧ i < 256 := ⟨low, high⟩
    simp only [contains, ite_eq_left fits, Except.ok.injEq]
    exact Bool.eq_iff_iff.mpr ((ordinal_iff _ _ low high).trans found.symm)
  | @width i outOfRange =>
    have bad : ¬(0 ≤ i ∧ i < 256) := by omega
    simp only [contains, ite_eq_right bad]
  | needleType notBytes notInt =>
    cases needle with
    | bytes => exact (notBytes _ rfl).elim
    | scalar value => cases value <;> first | rfl | exact (notInt _ rfl).elim
    | _ => rfl

private theorem contains_total (target : Array UInt8) (needle : Value) : ∃ out, Contains target needle out := by
  by_cases binary : ∃ bytes, needle = .bytes bytes
  · obtain ⟨bytes, rfl⟩ := binary
    exact ⟨_, .binary (search_iff target bytes)⟩
  by_cases ordinal : ∃ i, needle = .scalar (.int i)
  · obtain ⟨i, rfl⟩ := ordinal
    by_cases fits : 0 ≤ i ∧ i < 256
    · exact ⟨_, .ordinal fits.1 fits.2 (ordinal_iff target i fits.1 fits.2)⟩
    · exact ⟨_, .width (by omega)⟩
  exact ⟨_, .needleType (fun bytes eq => binary ⟨bytes, eq⟩) (fun i eq => ordinal ⟨i, eq⟩)⟩

theorem contains_iff (target : Array UInt8) (needle : Value) (out : Except Error Bool) :
    Contains target needle out ↔ contains target needle = out := by
  refine ⟨contains_eq, ?_⟩
  rintro rfl
  obtain ⟨_, ran⟩ := contains_total target needle
  exact (contains_eq ran).symm ▸ ran

end Silmaril.Proofs.Languages.Starlark.Lists.BinaryMembership
