module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Thms

/-! # Full-predicate tests produced by the structural comparator and singleton display -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Proofs

open Classical in
noncomputable def eqAll {β : Type} (a b : β) := decide (∀ p : β → Bool, (if p a then p b else true) = true)
def notB (x : Bool) := if x then false else true
noncomputable def single {β : Type} (a b : β) := notB (if notB (eqAll a b) then true else false)

theorem eqAll_iff {α : Type} (a b : α) : eqAll a b = true ↔ a = b := by
  classical
  simp only [eqAll, decide_eq_true_eq]
  constructor
  · intro h
    simpa using h (fun z => decide (a = z))
  · rintro rfl p
    cases p a <;> rfl

theorem only_one {α : Type} (a : α) : Sets.elements (single a) = {a} := by
  ext y
  change single a y = true ↔ y = a
  simpa [single, notB, eqAll_iff] using (eq_comm : a = y ↔ y = a)

end Silmaril.Logic.Lem.Library.Collections.Client.Proofs
