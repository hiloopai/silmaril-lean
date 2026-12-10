module

public import Silmaril.Semantics.Relational.ForeignKey.Defs

public section

namespace Silmaril.Proofs.Relational.ForeignKey

open Silmaril.Relational.ForeignKey

variable {C P K : Type} (r : Relation C P K)

theorem ok_iff (ps : List P) (c : C) : r.ok ps c = true ↔ r.Satisfied ps c := by
  simp [Relation.ok, Relation.witness, Relation.Satisfied, Relation.Exempt, Relation.Witness]

theorem count_zero_iff (cs : List C) (ps : List P) :
    r.count cs ps = 0 ↔ r.Holds cs ps := by
  simp [Relation.count, Relation.violations, Relation.Holds, ← ok_iff]

theorem count_cons_child (cs : List C) (ps : List P) (c : C) :
    r.count (c :: cs) ps = r.count cs ps + if r.ok ps c then 0 else 1 := by
  cases h : r.ok ps c <;> simp [Relation.count, Relation.violations, h]

theorem count_cons_parent (cs : List C) (ps : List P) (p : P) :
    r.count cs (p :: ps) + r.repairs cs ps p = r.count cs ps := by
  have add (c : C) : r.ok (p :: ps) c = (r.ok ps c || r.witness c p) := by
    simp [Relation.ok, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [count_cons_child, count_cons_child, add]
    unfold Relation.repairs Relation.violations at *
    cases a : r.ok ps c <;> cases b : r.witness c p <;>
      simp [a, b] at * <;> omega

/-- If no existing parent can witness a child referencing the added key,
the repair count is exactly the number of referencing children. -/
theorem repairs_eq_references (cs : List C) (ps : List P) (p : P)
    (unique : ∀ c ∈ cs, r.references c p = true → ∀ q ∈ ps, r.witness c q = false) :
    r.repairs cs ps p = (cs.filter fun c => r.references c p).length := by
  unfold Relation.repairs Relation.violations
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro c hc
  have h := unique c hc
  unfold Relation.references Relation.ok at *
  cases a : r.components.any (r.childNull c) <;> cases b : r.witness c p <;>
    simp [a, b] at *
  exact h

theorem total_zero_iff {DB : Type} (edges : List (Edge DB)) (d : DB) :
    total edges d = 0 ↔ Valid edges d := by
  induction edges with
  | nil => simp [total, Valid]
  | cons e es ih =>
    change e.count d + total es d = 0 ↔ _
    simp [Valid, Edge.count, count_zero_iff, ih]

end Silmaril.Proofs.Relational.ForeignKey
