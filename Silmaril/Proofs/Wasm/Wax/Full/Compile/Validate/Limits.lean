module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Limits.Defs

public section

/-! # Memory and table limits: checker proofs -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem checkBounds_ok_iff {b : Nat} {l : Limits} :
    checkBounds b l = .ok () ↔ BoundedBy b l := by
  rcases l with ⟨mn, mx, a, p, s⟩
  cases mx with
  | none =>
    simp only [checkBounds]
    split
    · exact ⟨fun _ => ⟨by assumption, by simp⟩, fun _ => rfl⟩
    · exact ⟨by simp, fun h => absurd h.min_le ‹_›⟩
  | some m =>
    simp only [checkBounds]
    constructor
    · intro h
      split at h
      · split at h
        · exact ⟨by simp; omega, by simp; omega⟩
        · simp at h
      · simp at h
    · rintro ⟨-, h₂⟩
      have := h₂ m rfl
      simp_all

private theorem pageSize_ok_iff (p : Option Nat) :
    (!(p == none || p == some 0 || p == some 16)) = false ↔
      (p = none ∨ p = some 0 ∨ p = some 16) := by
  cases p with
  | none => simp
  | some n => by_cases h0 : n = 0 <;> by_cases h16 : n = 16 <;> simp_all

theorem checkMemLimits_ok_iff {l : Limits} : checkMemLimits l = .ok () ↔ MemLimitsOk l := by
  unfold checkMemLimits
  by_cases hp : (!(l.pageSizeLog2 == none || l.pageSizeLog2 == some 0 ||
      l.pageSizeLog2 == some 16)) = true
  · simp only [hp, ite_true, reduceCtorEq, false_iff]
    intro h
    have := (pageSize_ok_iff _).mpr h.pageSize
    simp_all
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.false_eq_true, ite_false]
    by_cases hs : (l.shared && l.max.isNone) = true
    · simp only [hs, ite_true, reduceCtorEq, false_iff]
      intro h
      have := h.sharedMax
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hs
      simp_all
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ite_false, checkBounds_ok_iff]
      constructor
      · intro hb
        refine ⟨(pageSize_ok_iff _).mp hp, fun h => ?_, hb⟩
        cases hm : l.max <;> simp_all
      · exact fun h => h.bounded

theorem checkTableLimits_ok_iff {l : Limits} :
    checkTableLimits l = .ok () ↔ TableLimitsOk l := by
  unfold checkTableLimits
  cases hp : l.pageSizeLog2 with
  | some _ =>
    simp only [Option.isSome_some, ite_true, reduceCtorEq, false_iff]
    exact fun h => by simp [h.noPageSize] at hp
  | none =>
    cases hs : l.shared with
    | true =>
      simp only [Option.isSome_none, ite_true, reduceCtorEq, false_iff,
        Bool.false_eq_true, ite_false]
      exact fun h => by simp [h.notShared] at hs
    | false =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, checkBounds_ok_iff]
      exact ⟨fun hb => ⟨hp, hs, hb⟩, fun h => h.bounded⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate
