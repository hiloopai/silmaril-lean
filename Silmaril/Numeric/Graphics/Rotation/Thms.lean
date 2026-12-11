module

public import Silmaril.Numeric.Graphics.Rotation.Defs
public import Silmaril.Numeric.Graphics.Shader.Thms
import Silmaril.Proofs.Numeric.Graphics.Rotation.Laws

/-! # Composition, length and matrix representation of quaternion rotations -/

public section

namespace Silmaril.Numeric.Graphics.Rotation

variable {R : Type*} [CommRing R]

@[simp] theorem vector_embed (v : Vec3 R) : vector (embed v) = v :=
  Proofs.Numeric.Graphics.Rotation.vector_embed v

theorem embed_act (q : Quaternion R) (v : Vec3 R) :
    embed (act q v) = q * embed v * star q :=
  Proofs.Numeric.Graphics.Rotation.embed_act q v

@[simp] theorem act_one (v : Vec3 R) : act 1 v = v := by simp [act]

theorem act_neg (q : Quaternion R) (v : Vec3 R) : act (-q) v = act q v := by simp [act]

theorem act_mul (p q : Quaternion R) (v : Vec3 R) :
    act (p * q) v = act p (act q v) :=
  Proofs.Numeric.Graphics.Rotation.act_mul p q v

theorem normSq_embed (v : Vec3 R) : Quaternion.normSq (embed v) = Vec3.dot v v :=
  Proofs.Numeric.Graphics.Rotation.normSq_embed v

theorem dot_act_self (q : Quaternion R) (v : Vec3 R) :
    Vec3.dot (act q v) (act q v) = Quaternion.normSq q ^ 2 * Vec3.dot v v :=
  Proofs.Numeric.Graphics.Rotation.dot_act_self q v

theorem unit_length {q : Quaternion R} (h : Quaternion.normSq q = 1) (v : Vec3 R) :
    Vec3.dot (act q v) (act q v) = Vec3.dot v v := by simp [dot_act_self, h]

theorem unit_undo {q : Quaternion R} (h : Quaternion.normSq q = 1) (v : Vec3 R) :
    act (star q) (act q v) = v := by
  rw [← act_mul, Quaternion.star_mul_self, h, Quaternion.coe_one, act_one]

theorem mulVec_toMat3 (q : Quaternion R) (v : Vec3 R) :
    Shader.mulVec (toMat3 q) v = act q v :=
  Proofs.Numeric.Graphics.Rotation.mulVec_toMat3 q v

theorem toMat3_mul (p q : Quaternion R) :
    toMat3 (p * q) = Shader.product (toMat3 p) (toMat3 q) := by
  funext j
  rw [Shader.product, mulVec_toMat3, toMat3, act_mul, toMat3]

theorem rotate?_eq_some [DecidableEq R] (q : Quaternion R) (v u : Vec3 R) :
    rotate? q v = some u ↔ Quaternion.normSq q = 1 ∧ act q v = u := by
  simp [rotate?]

theorem embed_mul (u v : Vec3 R) :
    (embed u * embed v).re = -Vec3.dot u v ∧
    vector (embed u * embed v) = Vec3.cross u v :=
  Proofs.Numeric.Graphics.Rotation.embed_mul u v

theorem toMat3_star (q : Quaternion R) :
    toMat3 (star q) = Shader.transpose (toMat3 q) :=
  Proofs.Numeric.Graphics.Rotation.toMat3_star q

theorem unit_orthogonal {q : Quaternion R} (h : Quaternion.normSq q = 1) :
    Shader.product (Shader.transpose (toMat3 q)) (toMat3 q) = Shader.diagonal 1 := by
  rw [← toMat3_star, ← toMat3_mul, Quaternion.star_mul_self, h, Quaternion.coe_one]
  funext j
  exact act_one _

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem inverse?_eq_some (p q : Quaternion K) :
    inverse? p = some q ↔ p ≠ 0 ∧ p⁻¹ = q := by
  simp [inverse?]

theorem inverse?_cancel {p q : Quaternion K} (h : inverse? p = some q) :
    p * q = 1 ∧ q * p = 1 := by
  obtain ⟨hp, rfl⟩ := (inverse?_eq_some p q).mp h
  exact ⟨mul_inv_cancel₀ hp, inv_mul_cancel₀ hp⟩

end Silmaril.Numeric.Graphics.Rotation
