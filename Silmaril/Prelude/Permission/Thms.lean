module

public import Silmaril.Prelude.Permission.Defs

/-! # Laws for three-bit read, write and execute permissions

The conversion theorems establish the bijection between the bounded mask and all eight semantic
tags. Flag theorems compare each mask view with independent tag semantics. The final checked
fixtures enumerate every encoding and both W^X outcomes.
-/

@[expose] public section

namespace Silmaril.Permission

namespace RWX

/-- Equal bounded masks are equal permission values. -/
@[ext] theorem ext {a b : RWX} (h : a.bits = b.bits) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- The semantic interpretation of every tag converts back to that tag. -/
@[simp] theorem toTag_ofTag (t : Tag) : toTag (ofTag t) = t := by
  cases t <;> rfl

/-- Every bounded mask converts to a tag and back unchanged. -/
theorem ofTag_toTag (p : RWX) : ofTag (toTag p) = p := by
  apply ext
  apply Fin.ext
  cases p with
  | mk bits =>
    cases bits with
    | mk n hn =>
      have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        have hp : hn = (by omega) := Subsingleton.elim _ _
        cases hp
        revert hn
        decide

/-- Read agrees with the independently defined read flag of the semantic view. -/
theorem read_toTag (p : RWX) : (toTag p).read = p.read := by
  cases p with
  | mk bits =>
    cases bits with
    | mk n hn =>
      have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        have hp : hn = (by omega) := Subsingleton.elim _ _
        cases hp
        revert hn
        decide

/-- Write agrees with the independently defined write flag of the semantic view. -/
theorem write_toTag (p : RWX) : (toTag p).write = p.write := by
  cases p with
  | mk bits =>
    cases bits with
    | mk n hn =>
      have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        have hp : hn = (by omega) := Subsingleton.elim _ _
        cases hp
        revert hn
        decide

/-- Execute agrees with the independently defined execute flag of the semantic view. -/
theorem execute_toTag (p : RWX) : (toTag p).execute = p.execute := by
  cases p with
  | mk bits =>
    cases bits with
    | mk n hn =>
      have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        have hp : hn = (by omega) := Subsingleton.elim _ _
        cases hp
        revert hn
        decide

/-- The mask read flag agrees with the independently defined tag read flag. -/
theorem read_ofTag (t : Tag) : (ofTag t).read = t.read := by
  cases t <;> rfl

/-- The mask write flag agrees with the independently defined tag write flag. -/
theorem write_ofTag (t : Tag) : (ofTag t).write = t.write := by
  cases t <;> rfl

/-- The mask execute flag agrees with the independently defined tag execute flag. -/
theorem execute_ofTag (t : Tag) : (ofTag t).execute = t.execute := by
  cases t <;> rfl

/-- W^X is exactly the negation of simultaneous write and execute permission. -/
theorem wxSafe_def (p : RWX) : p.wxSafe = !(p.write && p.execute) := rfl

/-- W^X safety as a proposition over the Boolean accessors. -/
theorem wxSafe_true_iff (p : RWX) :
    p.wxSafe = true ↔ ¬ (p.write = true ∧ p.execute = true) := by
  simp only [wxSafe]
  cases hwrite : p.write <;> cases hexec : p.execute <;> simp

/-- The checked W^X result for each semantic tag. -/
theorem wxSafe_ofTag (t : Tag) : (ofTag t).wxSafe = !(t.write && t.execute) := by
  cases t <;> rfl

end RWX

/-- All eight encodings and both W^X outcomes are kernel-checked fixtures. -/
theorem checked_fixtures :
    toTag ⟨⟨0, by decide⟩⟩ = .none ∧
    toTag ⟨⟨1, by decide⟩⟩ = .x ∧
    toTag ⟨⟨2, by decide⟩⟩ = .w ∧
    toTag ⟨⟨3, by decide⟩⟩ = .wx ∧
    toTag ⟨⟨4, by decide⟩⟩ = .r ∧
    toTag ⟨⟨5, by decide⟩⟩ = .rx ∧
    toTag ⟨⟨6, by decide⟩⟩ = .rw ∧
    toTag ⟨⟨7, by decide⟩⟩ = .rwx ∧
    (ofTag .none).wxSafe = true ∧
    (ofTag .r).wxSafe = true ∧
    (ofTag .w).wxSafe = true ∧
    (ofTag .x).wxSafe = true ∧
    (ofTag .rw).wxSafe = true ∧
    (ofTag .rx).wxSafe = true ∧
    (ofTag .wx).wxSafe = false ∧
    (ofTag .rwx).wxSafe = false := by
  decide

end Silmaril.Permission
