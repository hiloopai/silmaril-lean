module

public import Silmaril.Semantics.Relational.ForeignKey.Incremental.Defs

public section

namespace Silmaril.Proofs.Relational.ForeignKey

open Silmaril.Relational.ForeignKey

variable {C P K DB : Type} {r : Relation C P K}

theorem delta_eq {a b : Rows C P} (edit : Edit r a b) :
    edit.delta = (r.count b.1 b.2 : Int) - r.count a.1 a.2 := by
  induction edit with
  | child cs ps c =>
    simp only [Edit.delta, Relation.count_cons_child]
    split <;> omega
  | parent cs ps p exclusive =>
    have eq := r.count_cons_parent cs ps p
    rw [r.repairs_eq_references cs ps p exclusive] at eq
    simp only [Edit.delta]
    omega
  | @reorder a b hc hp =>
    have same (c : C) : r.ok a.2 c = r.ok b.2 c := by
      simp only [Relation.ok, hp.any_eq]
    have eq := (hc.filter fun c => !r.ok b.2 c).length_eq
    simp only [Edit.delta, Relation.count, Relation.violations, same, eq, Int.sub_self]
  | reverse _ ih => simp only [Edit.delta, ih]; omega
  | seq _ _ ih₁ ih₂ => simp only [Edit.delta, ih₁, ih₂]; omega

theorem events_eq {a b : DB} {edges : List (Edge DB)} (plan : Plan a b edges) :
    plan.events = changes edges a b := by
  induction plan with
  | nil => rfl
  | cons e edit rest ih =>
    rw [Plan.events, delta_eq edit, ih]
    rfl

end Silmaril.Proofs.Relational.ForeignKey
