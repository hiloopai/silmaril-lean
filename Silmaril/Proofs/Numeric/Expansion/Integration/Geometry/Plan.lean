module

public import Silmaril.Numeric.Expansion.Integration.Geometry.Defs
import Mathlib.Tactic.Ring

/-! # Transport of a graded relation along the straight-line plans -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Geometry

open Silmaril.Numeric.Expansion.Geometry

variable {α β γ : Type} {t : Arithmetic α} {u : Arithmetic β}
  {R : ℕ → α → β → Prop}

theorem eval_related (h : t.Preserves u R) (q : Query γ) (f : γ → α) (g : γ → β)
    (hx : ∀ x ∈ q.coords, R 1 (f x) (g x)) :
    R q.degree (t.eval (q.map f)) (u.eval (q.map g)) := by
  cases q <;>
    simp only [Query.degree, Query.map, Point2.map, Point3.map, Arithmetic.eval,
      Arithmetic.delta2, Arithmetic.delta3, Arithmetic.triple, Arithmetic.cross,
      Arithmetic.lift3, Arithmetic.lift2]
  all_goals
    simp only [Query.coords, List.forall_mem_cons] at hx
    repeat' first
      | apply h.add
      | apply h.sub
      | apply h.mul (i := 1) (j := 1)
      | apply h.mul (i := 1) (j := 2)
      | apply h.mul (i := 2) (j := 2)
      | apply h.mul (i := 2) (j := 3)
      | solve | simp only [hx]

theorem scaled (q : Query γ) (f g : γ → ℚ) (s : ℚ)
    (h : ∀ x ∈ q.coords, f x = g x * s) :
    polynomial (q.map f) = polynomial (q.map g) * s ^ q.degree := by
  have hp : (Arithmetic.scalar ℚ).Preserves (Arithmetic.scalar ℚ)
      (fun i a b => a = b * s ^ i) := by
    constructor
    · intro i x y X Y hx hy
      simp only [Arithmetic.scalar, hx, hy, add_mul]
    · intro i x y X Y hx hy
      simp only [Arithmetic.scalar, hx, hy, sub_mul]
    · intro i j x y X Y hx hy
      simp only [Arithmetic.scalar, hx, hy, pow_add]
      ring
  exact eval_related hp q f g (fun x hx => by simpa using h x hx)

theorem cast_eval (q : Query γ) (f : γ → ℤ) :
    polynomial (q.map fun x => (f x : ℚ)) = ((Arithmetic.scalar ℤ).eval (q.map f) : ℚ) := by
  have h : (Arithmetic.scalar ℚ).Preserves (Arithmetic.scalar ℤ)
      (fun _ a b => a = (b : ℚ)) := by
    constructor <;> intros <;> simp_all [Arithmetic.scalar]
  exact eval_related h q _ f (fun _ _ => rfl)

end Silmaril.Proofs.Numeric.Expansion.Geometry
