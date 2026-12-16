module

public import Silmaril.SSA.LawsAudit.Countdown.Defs

/-!
# A well-founded countdown with no natural variant

New results for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§3.10 and `equations.md` §4.6. The witness calculation follows Silmaril's
`ExecutionComparison.Choice`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Countdown.Proofs

open Nom SepAlg Machine ExecutionComparison.Choice

/-- Every natural number can occur on the first back edge on the same heap. -/
theorem first (w : W) (n : Count) : edge w (some n) none := by
  refine (exits_op_iff (M := M) (a := a .count)).mpr
    ⟨inhaleSet (emptyFam .count) w, rfl, ?_, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
  change Res.mk ∅ (n, w) ∈ inhaleSet (A := Count) (emptyFam .count) w
  have hs : supp (𝔸 := ℕ) (n, (emp : W)) = ∅ :=
    Finset.subset_empty.mp (supp_subset (fun π _ => Prod.ext rfl (NomSepAlg.smul_emp π)))
  exact ⟨n, emp, w, rfl, join_emp _, by simp [hs], by rw [hs, Finset.empty_sdiff]⟩

/-- All back-edge chains terminate, even from the entry before the choice. -/
theorem wellFounded (w : W) : WellFounded (edge w) := by
  have acc : ∀ n : ℕ, Acc (edge w) (some ⟨n⟩) := by
    intro n
    induction n with
    | zero =>
      constructor
      rintro (_|m) h <;> cases h
    | succ n ih =>
      constructor
      rintro (_|m) h
      · cases h
      · have e : Count.mk n = m := Sum.inr.inj h
        exact e ▸ ih
  constructor
  rintro (_|n)
  · constructor
    rintro (_|m) h
    · cases h
    · exact acc m.val
  · exact acc n.val

/-- There is no natural-valued strictly decreasing variant on these entries. -/
theorem no_nat_rank (w : W) :
    ¬ ∃ f : Option Count → ℕ, ∀ x y, edge w x y → f x < f y := by
  rintro ⟨f, hf⟩
  have bound : ∀ n : ℕ, n ≤ f (some ⟨n⟩) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hf _ _ rfl))
  exact Nat.not_lt_of_ge (bound (f none)) (hf _ none (first w ⟨f none⟩))

end SSA.LawsAudit.Countdown.Proofs
