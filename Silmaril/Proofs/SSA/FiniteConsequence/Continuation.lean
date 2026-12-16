module

public import Silmaril.SSA.FiniteConsequence.Iteration
import Silmaril.Proofs.SSA.FiniteConsequence.Reach

/-! # Unfolding the first step and sequencing at all exits -/

public section

namespace Silmaril.Proofs.SSA.FiniteConsequence

open _root_.SSA.TypeModel Silmaril.SSA.FiniteConsequence Arrow

universe u
variable {D A B C : Type u}

private def drop (p : (D × A) × B) : D × B := (p.1.1, p.2)

private theorem drop_graph (r : D × A → Set B) (X : Set (D × A)) :
    drop '' graph r X = outputs r X := by
  ext ⟨d,b⟩
  constructor
  · rintro ⟨⟨⟨_, a⟩, _⟩, ⟨s, t⟩, e⟩
    cases e; exact ⟨a, s, t⟩
  · rintro ⟨a, s, t⟩
    exact ⟨((d,a),b), ⟨s, t⟩, rfl⟩

theorem iter_fix (g : Arrow (D × A) (B ⊕ A)) :
    g.iter = g.bind (Arrow.case (Arrow.pure Prod.snd) (reidx (fun p => (p.1.1, p.2)) g.iter)) := by
  apply Arrow.ext (Rel.iter_fix g.ret)
  intro X
  have eq : drop '' (right ⁻¹' graph g.ret X) = continues g.ret X :=
    drop_graph (fun p => Sum.inr ⁻¹' g.ret p) X
  change g.small (reachable g.ret X) ↔
    g.small X ∧ True ∧ g.small (reachable g.ret (drop '' (right ⁻¹' graph g.ret X)))
  rw [eq, first_step g.ret X, g.union, true_and]

variable (g : Arrow (D × A) (B ⊕ A)) (h : Arrow (D × B) C)

private def post : Arrow (D × A) (C ⊕ A) :=
  g.bind (Arrow.case ((reidx drop h).bind (Arrow.pure fun p => Sum.inl p.2))
    (Arrow.pure fun p => Sum.inr p.2))

private theorem edge (p : D × A) (b : A) :
    Sum.inr b ∈ (post g h).ret p ↔ Sum.inr b ∈ g.ret p := by
  constructor
  · rintro ⟨(x | y), v, t⟩
    · obtain ⟨_, _, e⟩ := t
      cases e
    · cases t; exact v
  · exact fun t => ⟨.inr b, t, rfl⟩

theorem iter_bind :
    g.iter.bind (reidx (fun p => (p.1.1, p.2)) h) =
      (g.bind (Arrow.case ((reidx (fun p => (p.1.1, p.2)) h).bind (Arrow.pure fun p => Sum.inl p.2))
        (Arrow.pure fun p => Sum.inr p.2))).iter := by
  apply Arrow.ext (Rel.iter_bind g.ret h.ret)
  intro X
  have eq : drop '' (left ⁻¹' graph g.ret (reachable g.ret X)) = exits g.ret (reachable g.ret X) :=
    drop_graph (fun p => Sum.inl ⁻¹' g.ret p) _
  change g.small (reachable g.ret X) ∧ h.small (drop '' graph (Rel.iter g.ret) X) ↔
    (post g h).small (reachable (post g h).ret X)
  rw [← reachable_congr (edge g h), drop_graph, outputs_iter]
  change _ ↔ g.small (reachable g.ret X) ∧
    (h.small (drop '' (left ⁻¹' graph g.ret (reachable g.ret X))) ∧ True) ∧ True
  rw [eq, and_true, and_true]

end Silmaril.Proofs.SSA.FiniteConsequence
