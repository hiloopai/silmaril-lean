module

public import Silmaril.Logic.Lem.Library.Collections.Unavailable.Defs
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Logical

/-! # Coverage and non-interference of unbound collection specifications -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Unavailable
open Elaboration

variable {t : Surface.Target}

/-- Partial operations, extrema and HOL's ordered-list ARB remain genuine
imports. No operation with an internal meaning is treated as absent. -/
theorem eligible_iff (o : Op) (prover : t = .hol ∨ t = .isabelle) :
    eligible t o = true ↔ o.needs t = .foreign ∧ o ≠ .findMin ∧ o ≠ .findMax ∧ o ≠ .ordered := by
  rcases prover with rfl | rfl <;> cases o <;> decide +kernel

theorem count (prover : t = .hol ∨ t = .isabelle) :
    (catalog.filter (eligible t)).length = 24 := by
  rcases prover with rfl | rfl <;> decide +kernel

theorem candidate_missing {D} {lib : Supply D} {s d o} (h : candidate lib t s d = some o) :
    eligible t o = true ∧ lib o = none := by
  unfold candidate at h
  split at h <;> simp_all [Option.bind_eq_some_iff, guard]

theorem preserves {w v s d p} (h : (rules t).declaration w s d p v) :
    v = w ∧ p.spellings = [] ∧ p.values = [] := by
  obtain ⟨record, eq⟩ := h
  cases d; cases record; exact ⟨eq, rfl, rfl⟩

theorem checked {w v s span x ascii ty p}
    (h : (rules t).declaration w s ⟨span, .spec x ascii ty⟩ p v) :
    ascii = none ∧ ∃ o, eligible t o = true ∧ Origin t s {} o (.spec x none ty) ∧
      p = site o ∧ s.visible.values.lookup x.val = none ∧ v.lookup o.slot.key = none := by
  obtain ⟨record, rfl⟩ := h
  cases record with
  | spec o on src absent free => exact ⟨rfl, o, on, src, rfl, free, absent⟩

end Silmaril.Logic.Lem.Library.Collections.Unavailable
