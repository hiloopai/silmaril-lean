module

public import Silmaril.SSA.FiniteConsequence.Defs

/-! # Sequencing and finite coproducts of computations with ideals -/

public section

namespace Silmaril.Proofs.SSA.FiniteConsequence

open _root_.SSA.TypeModel Silmaril.SSA.FiniteConsequence Arrow

universe u
variable {D E A B C : Type u}

theorem reidx_id (f : Arrow D A) : reidx id f = f :=
  Arrow.ext rfl fun X => by simp [reidx]

theorem reidx_comp (u : C → E) (v : E → D) (f : Arrow D A) :
    reidx (v ∘ u) f = reidx u (reidx v f) :=
  Arrow.ext rfl fun X => by simp [reidx, Set.image_image]

theorem pure_bind (v : D → A) (g : Arrow (D × A) B) :
    (Arrow.pure v).bind g = reidx (fun d => (d, v d)) g := by
  apply Arrow.ext (Rel.pure_bind v g.ret)
  intro X
  have eq : graph (Rel.pure v) X = (fun d => (d, v d)) '' X := by
    ext ⟨d, a⟩
    simp [graph, Rel.pure, eq_comm]
  simp only [Arrow.bind, Arrow.pure, reidx, eq, true_and]

theorem bind_pure (f : Arrow D A) : f.bind (Arrow.pure Prod.snd) = f :=
  Arrow.ext (Rel.bind_pure f.ret) fun _ => ⟨And.left, fun a => ⟨a, trivial⟩⟩

theorem bind_assoc (f : Arrow D A) (g : Arrow (D × A) B) (h : Arrow (D × B) C) :
    (f.bind g).bind h = f.bind (g.bind (reidx (fun p => (p.1.1, p.2)) h)) := by
  apply Arrow.ext (Rel.bind_assoc f.ret g.ret h.ret)
  intro X
  have eq : (fun p => (p.1.1, p.2)) '' graph g.ret (graph f.ret X) =
      graph (Rel.bind f.ret g.ret) X := by
    ext ⟨d, b⟩
    constructor
    · rintro ⟨⟨⟨_, a⟩, _⟩, ⟨⟨hd, ha⟩, hb⟩, eq⟩
      cases eq
      exact ⟨hd, a, ha, hb⟩
    · rintro ⟨hd, a, ha, hb⟩
      exact ⟨((d, a), b), ⟨⟨hd, ha⟩, hb⟩, rfl⟩
  simp only [Arrow.bind, reidx, eq, and_assoc]

theorem reidx_bind (u : E → D) (f : Arrow D A) (g : Arrow (D × A) B) :
    reidx u (f.bind g) = (reidx u f).bind (reidx (fun p => (u p.1, p.2)) g) := by
  refine Arrow.ext rfl ?_
  intro X
  have eq : graph f.ret (u '' X) = (fun p => (u p.1, p.2)) '' graph (fun e => f.ret (u e)) X := by
    ext ⟨d, a⟩
    constructor
    · rintro ⟨⟨e, he, rfl⟩, ha⟩
      exact ⟨(e, a), ⟨he, ha⟩, rfl⟩
    · rintro ⟨⟨e, _⟩, ⟨he, ha⟩, eq⟩
      cases eq
      exact ⟨⟨e, he, rfl⟩, ha⟩
  simp only [reidx, Arrow.bind, eq]

theorem inl_case (f : Arrow (D × A) C) (g : Arrow (D × B) C) :
    reidx left (Arrow.case f g) = f := by
  refine Arrow.ext rfl ?_
  intro X
  have same : left ⁻¹' (left (B := B) '' X) = X := by ext ⟨d, a⟩; simp [left, Prod.exists]
  have other : right ⁻¹' (left (B := B) '' X) = ∅ := by ext ⟨d, b⟩; simp [left, right]
  simp only [reidx, Arrow.case, same, other, g.empty, and_true]

theorem inr_case (f : Arrow (D × A) C) (g : Arrow (D × B) C) :
    reidx right (Arrow.case f g) = g := by
  refine Arrow.ext rfl ?_
  intro X
  have same : right ⁻¹' (right (A := A) '' X) = X := by ext ⟨d, b⟩; simp [right, Prod.exists]
  have other : left ⁻¹' (right (A := A) '' X) = ∅ := by ext ⟨d, a⟩; simp [left, right]
  simp only [reidx, Arrow.case, same, other, f.empty, true_and]

theorem case_ext {f g : Arrow (D × (A ⊕ B)) C} (l : reidx left f = reidx left g)
    (r : reidx right f = reidx right g) : f = g := by
  apply Arrow.ext
  · funext ⟨d, x⟩
    cases x with
    | inl a => exact congrArg (fun t => t.ret (d, a)) l
    | inr b => exact congrArg (fun t => t.ret (d, b)) r
  intro X
  have eq : X = left '' (left ⁻¹' X) ∪ right '' (right ⁻¹' X) := by
    ext ⟨d, a | b⟩ <;> simp [left, right, Prod.exists]
  rw [eq, f.union, g.union]
  exact and_congr (iff_of_eq (congrArg (fun a => a.small (left ⁻¹' X)) l))
    (iff_of_eq (congrArg (fun a => a.small (right ⁻¹' X)) r))

theorem abort_ext (f g : Arrow (D × PEmpty.{u+1}) C) : f = g := by
  apply Arrow.ext (funext fun p => p.2.elim)
  intro X
  have eq : X = ∅ := Set.ext fun p => p.2.elim
  simp [eq, f.empty, g.empty]

end Silmaril.Proofs.SSA.FiniteConsequence
