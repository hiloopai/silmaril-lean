module

public import Silmaril.Formats.Compression.Lossless.Analysis.Length.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Length

open Silmaril.Formats.Compression.Lossless
open Silmaril.Formats.Compression.Lossless.Analysis

universe u

variable {α : Type u}

/-- A nonempty predicate on naturals has a least element. -/
theorem exists_min {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  apply Classical.byContradiction
  intro none
  have : ∀ n, ∀ k, k ≤ n → ¬ P k := by
    intro n
    induction n with
    | zero =>
      intro k hk pk
      exact none ⟨k, pk, fun m _ => by omega⟩
    | succ n ih =>
      intro k hk pk
      apply none
      refine ⟨k, pk, fun m pm => ?_⟩
      apply Classical.byContradiction
      intro lt
      exact ih m (by omega) pm
  obtain ⟨n, pn⟩ := h
  exact this n n (Nat.le_refl n) pn

theorem isMinLength_unique {R : Rel α} {x : α} {m n : Nat} (hm : IsMinLength R x m) (hn : IsMinLength R x n) :
    m = n :=
  Nat.le_antisymm (hm.2 n hn.1) (hn.2 m hm.1)

theorem minLength_eq_none_iff (R : Rel α) (x : α) : minLength R x = none ↔ ¬ ∃ stored, R stored x := by
  unfold minLength
  split
  · rename_i h
    obtain ⟨n, ⟨stored, hs, _⟩, _⟩ := h
    simp only [reduceCtorEq, false_iff, Classical.not_not]
    exact ⟨stored, hs⟩
  · rename_i h
    simp only [true_iff]
    rintro ⟨stored, hs⟩
    exact h (exists_min ⟨stored.length, stored, hs, rfl⟩)

theorem minLength_eq_some_iff (R : Rel α) (x : α) (n : Nat) : minLength R x = some n ↔ IsMinLength R x n := by
  unfold minLength
  split
  · rename_i h
    have spec := Classical.choose_spec h
    constructor
    · intro e
      cases e
      exact spec
    · intro hn
      exact congrArg some (isMinLength_unique spec hn)
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro hn
    exact h ⟨n, hn⟩

theorem storedLength_identity (x : Bytes) (n : Nat) : StoredLength Rel.identity x n ↔ n = x.length := by
  constructor
  · rintro ⟨stored, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨x, rfl, rfl⟩

theorem minLength_identity (x : Bytes) : minLength Rel.identity x = some x.length := by
  rw [minLength_eq_some_iff]
  refine ⟨(storedLength_identity x _).mpr rfl, fun m hm => ?_⟩
  rw [(storedLength_identity x m).mp hm]
  exact Nat.le_refl _

theorem storedLength_andThen (R : Rel α) (C : Rel Bytes) (x : α) (n : Nat) :
    StoredLength (R.andThen C) x n ↔ ∃ mid, R mid x ∧ StoredLength C mid n := by
  constructor
  · rintro ⟨stored, ⟨mid, hc, hr⟩, len⟩; exact ⟨mid, hr, stored, hc, len⟩
  · rintro ⟨mid, hr, stored, hc, len⟩; exact ⟨stored, ⟨mid, hc, hr⟩, len⟩

theorem isMinLength_andThen_iff (R : Rel α) (C : Rel Bytes) (x : α) (n : Nat) :
    IsMinLength (R.andThen C) x n ↔
      (∃ mid, R mid x ∧ StoredLength C mid n) ∧ ∀ mid, R mid x → ∀ m, StoredLength C mid m → n ≤ m := by
  unfold IsMinLength
  simp only [storedLength_andThen]
  constructor
  · rintro ⟨h, least⟩; exact ⟨h, fun mid hr m hm => least m ⟨mid, hr, hm⟩⟩
  · rintro ⟨h, least⟩; exact ⟨h, fun m ⟨mid, hr, hm⟩ => least mid hr m hm⟩

theorem isMinLength_mono {R S : Rel α} (le : ∀ stored x, R stored x → S stored x) {x : α} {m n : Nat}
    (hr : IsMinLength R x n) (hs : IsMinLength S x m) : m ≤ n := by
  obtain ⟨stored, h, len⟩ := hr.1
  exact hs.2 n ⟨stored, le _ _ h, len⟩

/-- Under a lawful codec, intermediates of equal length need not have equal minimum stored lengths. -/
def onlyZero : Rel Bytes := fun stored plain => plain = [0] ∧ stored = []

theorem minLength_not_of_length :
    onlyZero.Lawful ∧ ([0] : Bytes).length = ([1] : Bytes).length ∧
      minLength onlyZero [0] = some 0 ∧ minLength onlyZero [1] = none := by
  refine ⟨fun hx hy => hx.1.trans hy.1.symm, rfl, ?_, ?_⟩
  · rw [minLength_eq_some_iff]
    exact ⟨⟨[], ⟨rfl, rfl⟩, rfl⟩, fun m _ => Nat.zero_le m⟩
  · rw [minLength_eq_none_iff]
    rintro ⟨stored, h, _⟩
    cases h

end Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Length
