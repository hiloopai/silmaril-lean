module

public import Silmaril.Numeric.Graphics.Rotation.Defs
import Silmaril.Numeric.Graphics.Shader.Thms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Numeric.Graphics.Rotation

open Silmaril.Numeric.Graphics Silmaril.Numeric.Graphics.Rotation

variable {R : Type*} [CommRing R]

theorem vector_embed (v : Vec3 R) : vector (embed v) = v := by
  funext i
  fin_cases i <;> rfl

theorem embed_act (q : Quaternion R) (v : Vec3 R) :
    embed (act q v) = q * embed v * star q := by
  apply Quaternion.ext
  · simp [embed]
    ring
  all_goals rfl

theorem act_mul (p q : Quaternion R) (v : Vec3 R) :
    act (p * q) v = act p (act q v) := by
  change vector ((p * q) * embed v * star (p * q)) = vector (p * embed (act q v) * star p)
  rw [embed_act, star_mul]
  simp only [mul_assoc]

theorem normSq_embed (v : Vec3 R) : Quaternion.normSq (embed v) = Vec3.dot v v := by
  rw [Quaternion.normSq_def']
  simp [embed, Vec3.dot, dotProduct, Fin.sum_univ_three, pow_two]

theorem dot_act_self (q : Quaternion R) (v : Vec3 R) :
    Vec3.dot (act q v) (act q v) = Quaternion.normSq q ^ 2 * Vec3.dot v v := by
  rw [← normSq_embed, embed_act, map_mul, map_mul, Quaternion.normSq_star, normSq_embed]
  ring

theorem mulVec_toMat3 (q : Quaternion R) (v : Vec3 R) :
    Shader.mulVec (toMat3 q) v = act q v := by
  funext i
  rw [Shader.mulVec_three]
  fin_cases i <;>
    simp [Vec3.dot, dotProduct, Fin.sum_univ_three, toMat3, act, vector, embed, Vec3.mk,
      Shader.diagonal] <;> ring

theorem embed_mul (u v : Vec3 R) :
    (embed u * embed v).re = -Vec3.dot u v ∧
    vector (embed u * embed v) = Vec3.cross u v := by
  constructor
  · simp [embed, Vec3.dot, dotProduct, Fin.sum_univ_three]
    ring
  · funext i
    fin_cases i <;> simp [embed, vector, Vec3.mk, Vec3.cross, cross_apply] <;> ring

theorem toMat3_star (q : Quaternion R) :
    toMat3 (star q) = Shader.transpose (toMat3 q) := by
  funext j i
  fin_cases j <;> fin_cases i <;>
    simp [toMat3, Shader.transpose, Shader.diagonal, act, vector, embed, Vec3.mk] <;> ring

end Silmaril.Proofs.Numeric.Graphics.Rotation
