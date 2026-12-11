module

public import Silmaril.Numeric.Expansion.Integration.Geometry.Matrices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Cofactor expansion and translation of the lift column -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Geometry

open Silmaril.Numeric.Expansion.Geometry

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

private def translated {n : ℕ} (A : Mat (n + 1)) : Mat n :=
  fun i j => A i.castSucc j.castSucc - A (Fin.last n) j.castSucc

private theorem drop_last {n : ℕ} (A : Mat (n + 1)) (ha : ∀ i, A i (Fin.last n) = 1) :
    A.det = (translated A).det := by
  let k := Fin.last n
  let c := fun i => if i = k then (0 : ℚ) else -1
  let B : Mat (n + 1) := fun i j => A i j + c i * A k j
  have h := Matrix.det_eq_of_forall_row_eq_smul_add_const (A := B) (B := A)
    c k (by simp [c]) (fun _ _ => rfl)
  rw [← h, Matrix.det_succ_column B k, Finset.sum_eq_single k]
  · have hm : B.submatrix k.succAbove k.succAbove = translated A := by
      ext i j
      rw [Matrix.submatrix_apply]
      simp [k, B, c, translated, sub_eq_add_neg]
    rw [hm, (Even.add_self _).neg_one_pow]
    simp [B, c, k, ha]
  · intro i _ hi
    simp [B, c, hi, k, ha]
  · simp

private theorem circle_center (p : Fin 4 → Point2 ℚ) (o : Point2 ℚ) :
    (circleRows p o).det = (circleRows p ⟨0, 0⟩).det := by
  let A := circleRows p ⟨0, 0⟩
  let c := ![-2 * o.x, -2 * o.y, 1, o.x^2 + o.y^2]
  have he : circleRows p o = A.updateCol 2 (fun k => ∑ i, c i • A k i) := by
    ext i j
    fin_cases j <;> simp [A, c, circleRows, Fin.sum_univ_succ, dist2]
    ring
  rw [he, Matrix.det_updateCol_sum]
  simp [c, A]

private theorem sphere_center (p : Fin 5 → Point3 ℚ) (o : Point3 ℚ) :
    (sphereRows p o).det = (sphereRows p ⟨0, 0, 0⟩).det := by
  let A := sphereRows p ⟨0, 0, 0⟩
  let c := ![-2 * o.x, -2 * o.y, -2 * o.z, 1, o.x^2 + o.y^2 + o.z^2]
  have he : sphereRows p o = A.updateCol 3 (fun k => ∑ i, c i • A k i) := by
    ext i j
    fin_cases j <;> simp [A, c, sphereRows, Fin.sum_univ_succ, dist3]
    ring
  rw [he, Matrix.det_updateCol_sum]
  simp [c, A]

private def vol {n : ℕ} [NeZero n] (A : Mat n) (a b c : Fin n) : ℚ :=
  A a 2 * (A b 0 * A c 1 - A b 1 * A c 0) -
  A b 2 * (A a 0 * A c 1 - A a 1 * A c 0) +
  A c 2 * (A a 0 * A b 1 - A a 1 * A b 0)

private theorem det3 (A : Mat 3) : A.det = vol A 0 1 2 := by
  rw [Matrix.det_fin_three]
  unfold vol
  ring

private theorem det4 (A : Mat 4) :
    A.det = (A 3 3 * vol A 0 1 2 - A 2 3 * vol A 0 1 3) +
      (A 1 3 * vol A 0 2 3 - A 0 3 * vol A 1 2 3) := by
  rw [Matrix.det_succ_column A 3, Fin.sum_univ_four]
  simp [det3, vol, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem polynomial_eq_det (q : Query ℚ) : polynomial q = signedDet q := by
  cases q with
  | orient3d a b c d =>
    simp only [signedDet]
    rw [drop_last _ (fun _ => rfl), det3]
    rfl
  | incircle a b c d =>
    simp only [signedDet]
    rw [← circle_center _ d, drop_last _ (fun _ => rfl), det3]
    simp [vol, translated, circleRows, dist2, pow_two, polynomial, Arithmetic.eval,
      Arithmetic.delta2, Arithmetic.triple, Arithmetic.cross, Arithmetic.lift2, Arithmetic.scalar]
  | insphere a b c d e =>
    simp only [signedDet]
    rw [← sphere_center _ e, drop_last _ (fun _ => rfl), det4]
    simp [vol, translated, sphereRows, dist3, pow_two, polynomial, Arithmetic.eval,
      Arithmetic.delta3, Arithmetic.triple, Arithmetic.cross, Arithmetic.lift3, Arithmetic.lift2,
      Arithmetic.scalar]

theorem orient3d_normal (a b c d : Point3 ℚ) :
    polynomial (.orient3d a b c d) = -normalDot a b c d := by
  simp only [polynomial, normalDot, Arithmetic.eval, Arithmetic.scalar, Arithmetic.delta3,
    Arithmetic.triple, Arithmetic.cross]
  ring

theorem incircle_power (a b c d o : Point2 ℚ) (r : ℚ)
    (ha : dist2 a o = r) (hb : dist2 b o = r) (hc : dist2 c o = r) :
    polynomial (.incircle a b c d) = (r - dist2 d o) * (planeRows ![a, b, c]).det := by
  rw [polynomial_eq_det, signedDet, ← circle_center _ o, drop_last _ (fun _ => rfl),
    det3, det3]
  simp [vol, translated, circleRows, planeRows, ha, hb, hc, ← mul_sub, ← mul_add]
  left
  ring

theorem insphere_power (a b c d e o : Point3 ℚ) (r : ℚ)
    (ha : dist3 a o = r) (hb : dist3 b o = r) (hc : dist3 c o = r) (hd : dist3 d o = r) :
    polynomial (.insphere a b c d e) = (r - dist3 e o) * polynomial (.orient3d a b c d) := by
  rw [polynomial_eq_det, signedDet, ← sphere_center _ o, drop_last _ (fun _ => rfl), det4,
    polynomial_eq_det, signedDet, det4]
  simp [vol, translated, sphereRows, spaceRows, ha, hb, hc, hd, ← mul_sub, ← mul_add]
  left
  ring

private theorem tuple4 {α : Type} (p : Fin 4 → α) : ![p 0, p 1, p 2, p 3] = p := by
  funext i
  fin_cases i <;> rfl

private theorem tuple5 {α : Type} (p : Fin 5 → α) : ![p 0, p 1, p 2, p 3, p 4] = p := by
  funext i
  fin_cases i <;> rfl

theorem orient3d_perm (p : Fin 4 → Point3 ℚ) (σ : Equiv.Perm (Fin 4)) :
    polynomial (.orient3d (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3))) =
      Equiv.Perm.sign σ * polynomial (.orient3d (p 0) (p 1) (p 2) (p 3)) := by
  simp only [polynomial_eq_det, signedDet, tuple4]
  rw [show ![p (σ 0), p (σ 1), p (σ 2), p (σ 3)] = p ∘ σ from tuple4 (p ∘ σ)]
  exact Matrix.det_permute σ (spaceRows p)

theorem incircle_perm (p : Fin 4 → Point2 ℚ) (σ : Equiv.Perm (Fin 4)) :
    polynomial (.incircle (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3))) =
      Equiv.Perm.sign σ * polynomial (.incircle (p 0) (p 1) (p 2) (p 3)) := by
  simp only [polynomial_eq_det, signedDet, tuple4]
  rw [show ![p (σ 0), p (σ 1), p (σ 2), p (σ 3)] = p ∘ σ from tuple4 (p ∘ σ)]
  exact Matrix.det_permute σ (circleRows p ⟨0, 0⟩)

theorem insphere_perm (p : Fin 5 → Point3 ℚ) (σ : Equiv.Perm (Fin 5)) :
    polynomial (.insphere (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3)) (p (σ 4))) =
      Equiv.Perm.sign σ * polynomial (.insphere (p 0) (p 1) (p 2) (p 3) (p 4)) := by
  simp only [polynomial_eq_det, signedDet, tuple5]
  rw [show ![p (σ 0), p (σ 1), p (σ 2), p (σ 3), p (σ 4)] = p ∘ σ from tuple5 (p ∘ σ)]
  exact Matrix.det_permute σ (sphereRows p ⟨0, 0, 0⟩)

end Silmaril.Proofs.Numeric.Expansion.Geometry
