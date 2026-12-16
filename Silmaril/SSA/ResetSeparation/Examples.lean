module

public import Silmaril.SSA.ResetSeparation.Thms

/-! Public clients of the separation for Neel Krishnaswami's M9. -/

public section

open SSA SSA.Ref SSA.ResetSeparation Silmaril.SSA.FixIgnores

example : Der bare E (.lab .part (M (Γ := [])) (.fix .stoup t) M) ∧
    Der bare E (.lab .part (M (Γ := [])) (hv Q (.fix .stoup t)) M) :=
  defined bare

/-- Even with the exit handler and precise assertion fixed, the rule fails. -/
example : ¬ (∀ v : RTm I [] (.prod L L) (.lab L),
    Der sg E (.lab .part R v M) →
    Der sg E (.eqLab R (onBack Q v) (hv Q (onBack Q v)) M) →
    Der sg E (.lab .part M (.fix .stoup v) M) →
    Der sg E (.lab .part M (hv Q (.fix .stoup v)) M) →
    Der sg E (.eqLab M (.fix .stoup v) (hv Q (.fix .stoup v)) M)) :=
  fun rule => not_derivable (rule t (rounds sg).1 premise (defined sg).1 (defined sg).2)

example : EqLab (M (Γ := [])) loop (hv Q loop) M ∧
    ¬ Der sg E (.eqLab (M (Γ := [])) loop (hv Q loop) M) :=
  ⟨conclusion_valid, not_derivable⟩

example : reset none (some 2) ∧ back (some 2) (some 1) ∧ back (some 1) (some 0) :=
  ⟨trivial, rfl, rfl⟩

example (j : Clock) : ¬ back (some 0) j := by
  cases j <;> simp [back]
