module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases.Defs

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases.Proofs
open Core Elaboration Literals Equations Enumeration

theorem dispatch_eq {α β : Type} {s : Set α} {xs : List α} (en : Sets.Enumerates s xs)
    (e : β) (one : α → β) (many : β) : Sets.cases s e one many = dispatch xs e one many := by
  rcases xs with _ | ⟨x, _ | ⟨y,ys⟩⟩
  · have eq : s = ∅ := by ext u; simp [← en.2]
    rw [eq, Sets.cases_empty]; rfl
  · have eq : s = {x} := by ext u; simp [← en.2]
    rw [eq, Sets.cases_singleton]; rfl
  · have hx : x ∈ s := (en.2 x).mp (by simp)
    have hy : y ∈ s := (en.2 y).mp (by simp)
    apply Sets.cases_many _ _ _ (Set.Nonempty.ne_empty ⟨x, hx⟩)
    rintro ⟨a,rfl⟩
    have ne := (List.nodup_cons.mp en.1).1
    exact ne (List.mem_cons.mpr (.inl (hx.trans hy.symm)))

variable {w : World} {h : Carriers w.types} (k : Kit h) (s : SetTerm w) (xs : List Nat) (X : Contents h s xs)

include X in
theorem test_eq (single : Bool) :
    value (k.2.test single s) = dispatch xs.dedup (!single) (fun _ => single) false := by
  let _ := w.types
  unfold value Term.value Patterns.Kit.test
  erw [k.2.dispatch_eq]
  exact dispatch_eq (X.symm ▸ dedup_enumerates xs) _ _ _

include X in
theorem pick_eq (n : Nat) (one : xs.dedup = [n]) (off : Closed w .nat) : value (k.2.pick s off) = n := by
  let _ := w.types
  unfold value Term.value Patterns.Kit.pick
  erw [k.2.dispatch_eq, dispatch_eq (X.symm ▸ dedup_enumerates xs), one]
  rfl

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases.Proofs
