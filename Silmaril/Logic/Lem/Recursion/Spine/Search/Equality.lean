module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Thms
public import Silmaril.Logic.Lem.Recursion.Ranked.Equality

/-! # Recognize the original key comparison without executing a quantifier -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search
open Core Pattern

variable {a k v : Ty 0} {w : Elaboration.World} {O : @Pattern.Observations w.types}
  (u : @Searcher w.frag w.types O w.runtime a k v)

def EqualKeys : Prop :=
  letI := w.types
  ∀ δ q z, u.guardTerm.value w.runtime δ q z = true ↔ z = q

def applied (op : Closed w.frag (Ranked.cmp k)) : Term w.frag ((one k).push k) .bool :=
  .app (.app (Ordered.weaken op) (.var 0)) (.var 1)

theorem reflects (op : Closed w.frag (Ranked.cmp k)) (shape : u.compare = applied op)
    (law : Ranked.Equality w op) : EqualKeys u := by
  intro δ q z
  obtain rfl : δ = Fin.elim0 := funext fun i => i.elim0
  simp only [Searcher.guardTerm, shape, applied, Term.value, Term.eval, Ordered.weaken_eval]
  exact law z q

/-- Require the actual application to the key followed by the query.
Unfold agreeing saved dictionaries with the existing Leibniz checker. -/
def equality? (on : w.rules.isSome) (fuel : Nat := 6) : Option (PLift (EqualKeys u)) :=
  match eq : u.compare.erase with
  | .app (.app f (.var i)) (.var j) => do
    if order : i = 0 ∧ j = 1 then
      let ⟨fn, hf⟩ ← Ranked.recover (Γ := (one k).push k) f (Ranked.cmp k)
      let ⟨op, ho⟩ ← Ranked.narrow (Γ := Fin.elim0) (fun i => i.elim0) fn
      let ⟨law⟩ ← Ranked.equality w on fuel op
      have shape : u.compare = applied op := Term.erase_injective (by
        simp only [eq, order.1, order.2, applied, Term.erase, Ordered.weaken, ho, hf])
      return ⟨reflects u op shape law⟩
    else none
  | _ => none

theorem hit_eq (law : EqualKeys u) (δ : TyEnv 0) :
    letI := w.types
    ∀ x q y, u.Hit δ x q y ↔ x = u.make.value w.runtime δ (q, y) := by
  let _ := w.types
  intro x q y
  change (∃ z, x = _ ∧ u.guardTerm.value w.runtime δ q z = true) ↔ _
  simp only [law δ q, exists_eq_right]

/-- Exhaustion is exactly absence of writes to this key. -/
theorem domain_eq (law : EqualKeys u) (δ : TyEnv 0) :
    letI := w.types
    ∀ q xs, (∃ y, u.Finds δ q xs y) ↔ ∃ y, u.make.value w.runtime δ (q, y) ∈ xs := by
  intro q xs
  simp only [u.domain_iff, hit_eq u law]
  exact ⟨fun ⟨_, mem, y, eq⟩ => ⟨y, eq ▸ mem⟩, fun ⟨y, mem⟩ => ⟨_, mem, y, rfl⟩⟩

end Silmaril.Logic.Lem.Recursion.Spine.Search
