module

public import Silmaril.Numeric.Expansion.Integration.Geometry.Expansion
public import Silmaril.Numeric.Expansion.Integration.Geometry.Matrices
import Silmaril.Proofs.Numeric.Expansion.Integration.Geometry.Determinant
import Silmaril.Proofs.Numeric.Expansion.Integration.Geometry.Filter
import Silmaril.Proofs.Numeric.Expansion.Integration.Geometry.Plan
import Silmaril.Proofs.Numeric.Expansion.Integration.Geometry.Refinement

/-! # Exact conventions and adaptive sign contracts -/

public section

namespace Silmaril.Numeric.Expansion.Geometry

open Ieee754

variable {α β γ : Type} {t : Arithmetic α} {u : Arithmetic β}
  {R : ℕ → α → β → Prop}

/-! ## Polynomial plans -/

/-- Transport one relation through all three plans, tracking the homogeneous degree. -/
theorem eval_related (h : t.Preserves u R) (q : Query γ) (f : γ → α) (g : γ → β)
    (hx : ∀ x ∈ q.coords, R 1 (f x) (g x)) :
    R q.degree (t.eval (q.map f)) (u.eval (q.map g)) :=
  Proofs.Numeric.Expansion.Geometry.eval_related h q f g hx

theorem scaled (q : Query γ) (f g : γ → ℚ) (s : ℚ)
    (h : ∀ x ∈ q.coords, f x = g x * s) :
    polynomial (q.map f) = polynomial (q.map g) * s ^ q.degree :=
  Proofs.Numeric.Expansion.Geometry.scaled q f g s h

theorem sign_scale (x s : ℚ) (hs : 0 < s) : sign (x * s) = sign x :=
  Proofs.Numeric.Expansion.Geometry.sign_scale x s hs

/-- Equality to the untranslated signed permutation determinant in argument order. -/
theorem polynomial_eq_det (q : Query ℚ) : polynomial q = signedDet q :=
  Proofs.Numeric.Expansion.Geometry.polynomial_eq_det q

/-- Positive below the oriented plane. -/
theorem orient3d_normal (a b c d : Point3 ℚ) :
    polynomial (.orient3d a b c d) = -normalDot a b c d :=
  Proofs.Numeric.Expansion.Geometry.orient3d_normal a b c d

/-- For counterclockwise a, b, c, positive inside the circle of squared radius r. -/
theorem incircle_power (a b c d o : Point2 ℚ) (r : ℚ)
    (ha : dist2 a o = r) (hb : dist2 b o = r) (hc : dist2 c o = r) :
    polynomial (.incircle a b c d) = (r - dist2 d o) * (planeRows ![a, b, c]).det :=
  Proofs.Numeric.Expansion.Geometry.incircle_power a b c d o r ha hb hc

/-- For positive orient3d, positive inside the sphere of squared radius r. -/
theorem insphere_power (a b c d e o : Point3 ℚ) (r : ℚ)
    (ha : dist3 a o = r) (hb : dist3 b o = r) (hc : dist3 c o = r) (hd : dist3 d o = r) :
    polynomial (.insphere a b c d e) = (r - dist3 e o) * polynomial (.orient3d a b c d) :=
  Proofs.Numeric.Expansion.Geometry.insphere_power a b c d e o r ha hb hc hd

theorem orient3d_perm (p : Fin 4 → Point3 ℚ) (σ : Equiv.Perm (Fin 4)) :
    polynomial (.orient3d (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3))) =
      Equiv.Perm.sign σ * polynomial (.orient3d (p 0) (p 1) (p 2) (p 3)) :=
  Proofs.Numeric.Expansion.Geometry.orient3d_perm p σ

theorem incircle_perm (p : Fin 4 → Point2 ℚ) (σ : Equiv.Perm (Fin 4)) :
    polynomial (.incircle (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3))) =
      Equiv.Perm.sign σ * polynomial (.incircle (p 0) (p 1) (p 2) (p 3)) :=
  Proofs.Numeric.Expansion.Geometry.incircle_perm p σ

theorem insphere_perm (p : Fin 5 → Point3 ℚ) (σ : Equiv.Perm (Fin 5)) :
    polynomial (.insphere (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3)) (p (σ 4))) =
      Equiv.Perm.sign σ * polynomial (.insphere (p 0) (p 1) (p 2) (p 3) (p 4)) :=
  Proofs.Numeric.Expansion.Geometry.insphere_perm p σ

/-! ## Packed coordinates -/

variable {F : Std.Interchange}

theorem balls_preserve : balls.Preserves (Arithmetic.scalar ℚ) (fun _ => Contains) :=
  Proofs.Numeric.Expansion.Geometry.balls_preserve

theorem enclosure (q : Packed F) (hq : Finite q) :
    Contains (estimate q) (determinant q * (2 / Filter.step F (commonShift q)) ^ q.degree) :=
  Proofs.Numeric.Expansion.Geometry.enclosure q hq

theorem estimate_bound (q : Packed F) :
    0 ≤ (estimate q).radius ∧ |(estimate q).center| + (estimate q).radius < 2 ^ q.filterBits :=
  Proofs.Numeric.Expansion.Geometry.estimate_bound q

theorem filter_sound (q : Packed F) (hq : Finite q) {s : Ordering}
    (hs : (estimate q).sign? = some s) : s = sign (determinant q) :=
  Proofs.Numeric.Expansion.Geometry.filter_sound q hq hs

theorem gridDet_exact (q : Packed F) (hq : Finite q) :
    determinant q = (gridDet q : ℚ) * Filter.step F 0 ^ q.degree :=
  Proofs.Numeric.Expansion.Geometry.gridDet_exact q hq

theorem gridDet_bound (q : Packed F) (hq : Finite q) :
    |gridDet q| ≤ q.terms * (2 * 2 ^ Filter.indexBits F) ^ q.degree :=
  Proofs.Numeric.Expansion.Geometry.gridDet_bound q hq

theorem decideWith_spec (refine : Packed F → Option Ordering) (q : Packed F)
    (hr : Finite q → ∀ s, refine q = some s → s = sign (determinant q)) :
    (decideWith refine q).map Predicate.Answer.sign =
      if Finite q then some (sign (determinant q)) else none :=
  Proofs.Numeric.Expansion.Geometry.decideWith_spec refine q hr

/-- Unconditional decision on every interchange encoding. -/
theorem decideGrid_spec (q : Packed F) :
    (decideGrid q).map Predicate.Answer.sign =
      if Finite q then some (sign (signedDet (q.map Filter.value))) else none := by
  rw [← polynomial_eq_det]
  exact decideWith_spec _ q (by simp)

/-! ## Partial expansion refinement -/

variable {t : Backend F α} {b : Bands α}

/-- Format-independent bound on a successful expansion, even without backend laws. -/
theorem expansion_length (q : Packed F) {xs : List α} (he : expansion? t q = some xs) :
    2 * xs.length ≤ q.terms * 4 ^ q.degree :=
  Proofs.Numeric.Expansion.Geometry.expansion_length q he

theorem expansion_spec (h : t.Lawful b) (q : Packed F) (hq : Finite q) {xs : List α}
    (he : expansion? t q = some xs) :
    Normal t.ops b xs ∧ value t.ops xs = determinant q :=
  Proofs.Numeric.Expansion.Geometry.expansion_spec h q hq he

theorem refine_sound (h : t.Lawful b) (q : Packed F) (hq : Finite q) {s : Ordering}
    (hs : refine? t q = some s) : s = sign (determinant q) :=
  Proofs.Numeric.Expansion.Geometry.refine_sound h q hq hs

/-- Rejection by any transform is allowed. Only nonfinite inputs yield no answer. -/
theorem adaptive_spec (h : t.Lawful b) (q : Packed F) :
    (adaptive t q).map Predicate.Answer.sign =
      if Finite q then some (sign (signedDet (q.map Filter.value))) else none := by
  rw [← polynomial_eq_det]
  exact decideWith_spec _ q (fun hq _ hs => refine_sound h q hq hs)

end Silmaril.Numeric.Expansion.Geometry
