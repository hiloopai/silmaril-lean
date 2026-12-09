module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Features.Defs

public section

/-! # Proposal feature gating: the checker decides the judgement -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem admits_iff {en : Proposal → Bool} {fs : List Proposal} :
    admits en fs = true ↔ Admits en fs := by
  simp [admits, Admits]

theorem firstDisabled?_eq_none_iff {en : Proposal → Bool} {fs : List Proposal} :
    firstDisabled? en fs = none ↔ Admits en fs := by
  simp [firstDisabled?, Admits]

/-- A reported feature is used and disabled. -/
theorem firstDisabled?_sound {en : Proposal → Bool} {fs : List Proposal} {f : Proposal}
    (h : firstDisabled? en fs = some f) : f ∈ fs ∧ en f = false := by
  have := List.find?_some h; have := List.mem_of_find?_eq_some h; simp_all [firstDisabled?]

theorem admits_append {en : Proposal → Bool} {fs gs : List Proposal} :
    Admits en (fs ++ gs) ↔ Admits en fs ∧ Admits en gs := by
  simp only [Admits, List.mem_append]; grind

/-- Upstream's gate with custom descriptors off rejects exactly the uses of custom
descriptors. -/
theorem admits_upstream_false {fs : List Proposal} :
    Admits (Proposal.upstream false) fs ↔ Proposal.customDescriptors ∉ fs := by
  simp only [Admits]
  constructor
  · intro h hm; exact absurd (h _ hm) (by decide)
  · intro h f hf; cases f <;> first | rfl | exact absurd hf h

/-- With custom descriptors on, upstream admits everything. -/
theorem admits_upstream_true (fs : List Proposal) : Admits (Proposal.upstream true) fs := by
  intro f _; cases f <;> rfl

end Silmaril.Wasm.Wax.Full.Validate
