module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Source

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Proofs
open Core Elaboration
variable {s : Scope} {bs : List Source.Binding} {i : Fin (names bs).length}
    {col : Nat} {ps : List String} {a : Ty ps.length}

private theorem at_column {ls b} (h : Head s ls b col) :
    emptyAt? b col = emptyPattern? h.pat.val := by
  obtain ⟨n, eq⟩ := h.original
  simp [emptyAt?, eq, ← h.index]

private def tag {b : Ty ps.length} : Source.Pattern b → Option Bool
  | .nil => some true
  | .cons .. => some false
  | _ => none

private theorem tag_eq {b : Ty ps.length} {q : Source.Pattern b} {p : Surface.PatternNode}
    (reads : q.Reads s.visible p) : ∀ v, tag q = some v → emptyPattern? p = some v := by
  induction reads <;> simp_all [tag, emptyPattern?]

theorem first_eq {α : Type} (p : Pair s bs i ps a col) (xs : List α) :
    first bs ((names bs).get i) col xs = some (if xs.isEmpty then p.z else p.c) := by
  have z := (at_column p.empty).trans (tag_eq p.nil true rfl)
  have c := (at_column p.nonempty).trans (tag_eq p.cons false rfl)
  unfold first
  rcases p.order with e | e <;> rw [e] <;> cases xs <;> simp [z, c]

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Proofs
