module

public import Silmaril.Numeric.Graphics.Bounds.Defs
import Silmaril.Numeric.Graphics.Rotation.Thms
import Silmaril.Numeric.Approx.Ball.Binary.Thms

public section

namespace Silmaril.Proofs.Numeric.Graphics.Bounds

open Silmaril.Numeric Silmaril.Numeric.Graphics Silmaril.Numeric.Graphics.Bounds
open Silmaril.Numeric.Graphics.Shader Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

variable {F : Std.Interchange} {n c r : Nat}

theorem collect?_at {α : Type*} {f : Shader.Vec n (Option α)} {v : Shader.Vec n α}
    (h : collect? f = some v) (i : Fin n) : f i = some (v i) := by
  unfold collect? at h
  split at h
  · cases h
    exact (Option.some_get _).symm
  · contradiction

theorem read?_sound {v : Shader.Vec n (Binary F)} {x : Shader.Vec n ℚ}
    (h : read? v = some x) (i : Fin n) : toValue (v i) = Value.finite (x i) := by
  obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp (collect?_at h i)
  rw [← he]
  exact ((Ball.toRat?_eq_some_iff _ _).mp hb).1

theorem readQuat?_sound {v : Shader.Vec 4 (Binary F)} {q : Quaternion ℚ}
    (h : readQuat? v = some q) (i : Fin 4) :
    toValue (v i) = Value.finite (Quaternion.equivTuple ℚ q i) := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  simpa only [Equiv.apply_symm_apply] using read?_sound hx i

theorem store?_sound {src : Shader.Vec n (Ball ℚ ℚ)} {v : Shader.Vec n (Binary F)}
    {out : Shader.Vec n (Stored F)} (h : store? src v = some out) (i : Fin n) :
    (out i).center = v i ∧ enclose (src i) ⊆ enclose (out i) := by
  have hi := collect?_at h i
  obtain ⟨_, _, _, _, he⟩ := Ball.withBinaryRadius?_eq_some_iff.mp hi
  exact ⟨congrArg Ball.center he, Ball.enclose_subset_withBinaryRadius? hi⟩

theorem round?_sound {x : Shader.Vec n ℚ} {out : Shader.Vec n (Stored F)}
    (h : round? F x = some out) (i : Fin n) :
    Value.finite (x i) ∈ enclose (out i) := by
  apply (store?_sound h i).2
  simp [Ball.mem_enclose_real]

theorem multiply?_sound {a b : Shader.Vec 4 (Binary F)} {out : Shader.Vec 4 (Stored F)}
    (h : multiply? a b = some out) :
    ∃ p q, readQuat? a = some p ∧ readQuat? b = some q ∧
      ∀ i, Value.finite (Quaternion.equivTuple ℚ (p * q) i) ∈ enclose (out i) := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨p, q, hp, hq, round?_sound h⟩

theorem inverse?_sound {a : Shader.Vec 4 (Binary F)} {out : Shader.Vec 4 (Stored F)}
    (h : inverse? a = some out) :
    ∃ p, readQuat? a = some p ∧ p ≠ 0 ∧
      ∀ i, Value.finite (Quaternion.equivTuple ℚ p⁻¹ i) ∈ enclose (out i) := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hn, rfl⟩ := (Rotation.inverse?_eq_some p q).mp hq
  exact ⟨p, hp, hn, round?_sound h⟩

theorem rotate?_sound {a : Shader.Vec 4 (Binary F)} {v : Vec3 (Binary F)} {out : Vec3 (Stored F)}
    (h : rotate? a v = some out) :
    ∃ q x, readQuat? a = some q ∧ read? v = some x ∧ Quaternion.normSq q = 1 ∧
      ∀ i, Value.finite (mulVec (Rotation.toMat3 q) x i : ℚ) ∈ enclose (out i) := by
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hu, rfl⟩ := (Rotation.rotate?_eq_some q x y).mp hy
  refine ⟨q, x, hq, hx, hu, ?_⟩
  rw [Rotation.mulVec_toMat3]
  exact round?_sound h

theorem mulVec?_sound {A : Mat c r (Binary F)} {v : Shader.Vec c (Binary F)}
    {out : Shader.Vec r (Stored F)} (h : mulVec? A v = some out) :
    ∃ M x, (∀ j, read? (A j) = some (M j)) ∧ read? v = some x ∧
      ∀ i, (out i).center = orderedMulVec A v i ∧
        Value.finite (mulVec M x i : ℚ) ∈ enclose (out i) := by
  obtain ⟨M, hM, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨M, x, collect?_at hM, hx, fun i => ?_⟩
  obtain ⟨hc, he⟩ := store?_sound h i
  exact ⟨hc, he (by simp [Ball.mem_enclose_real])⟩

theorem actionBall_mem {a b : QBall} {q : Quaternion ℝ} {v : Vec3 ℝ}
    (hq : q ∈ a.points dist) (hv : Rotation.embed v ∈ b.points dist) :
    Rotation.embed (Rotation.act q v) ∈ (actionBall a b).points dist := by
  rw [Rotation.embed_act]
  have hs : star q ∈ (a.map star 1).points dist := by
    simpa [Ball.mem_points, Ball.map, dist_eq_norm, ← star_sub, Quaternion.norm_star] using hq
  exact Ball.mul_mem (Ball.mul_mem hq hv) hs

theorem inverseBall_mem {a : QBall} {q : Quaternion ℝ}
    (hq : q ∈ a.points dist) (h : a.radius < ‖a.center‖) :
    q ≠ 0 ∧ q⁻¹ ∈ (inverseBall a).points dist := by
  have hd : ‖a.center - q‖ ≤ a.radius := by
    simpa [Ball.mem_points, dist_eq_norm, norm_sub_rev] using hq
  have hr := Ball.radius_nonneg hq
  have hl : ‖a.center‖ - a.radius ≤ ‖q‖ :=
    sub_le_comm.mp ((norm_sub_norm_le a.center q).trans hd)
  have hn := norm_pos_iff.mp ((sub_pos.mpr h).trans_le hl)
  have hc := norm_pos_iff.mp (hr.trans_lt h)
  refine ⟨hn, ?_⟩
  rw [Ball.mem_iff_norm]
  dsimp only [inverseBall]
  rw [inv_sub_inv' hn hc, norm_mul, norm_mul, norm_inv, norm_inv]
  gcongr

theorem realQuat_mul (p q : Quaternion ℚ) : realQuat (p * q) = realQuat p * realQuat q := by
  ext <;> simp [realQuat, sub_eq_add_neg]

theorem realQuat_normSq (q : Quaternion ℚ) :
    Quaternion.normSq (realQuat q) = (Quaternion.normSq q : ℚ) := by
  simp [Quaternion.normSq_def', realQuat]

theorem realQuat_inv (q : Quaternion ℚ) : realQuat q⁻¹ = (realQuat q)⁻¹ := by
  rw [Quaternion.inv_def, Quaternion.inv_def, realQuat_normSq]
  ext <;> simp [realQuat]

theorem componentBall_mem {q : Quaternion ℚ} {b : Shader.Vec 4 (Ball ℚ ℚ)}
    (h : ∀ i, Value.finite (Quaternion.equivTuple ℚ q i) ∈ enclose (b i)) :
    realQuat q ∈ (componentBall b).points dist := by
  have hs (i : Fin 4) : ((Quaternion.equivTuple ℚ q i : ℝ) - (b i).center) ^ 2 ≤
      ((b i).radius : ℝ)^2 := by
    have hi := Ball.mem_enclose_real.mp (h i)
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hi)).mpr hi
  rw [Ball.mem_iff_norm]
  unfold componentBall
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [pow_two, ← Quaternion.normSq_eq_norm_mul_self]
  rw [Quaternion.normSq_def', Quaternion.normSq_def']
  exact add_le_add (add_le_add (add_le_add (hs 0) (hs 1)) (hs 2)) (hs 3)

theorem realQuat_star (q : Quaternion ℚ) : realQuat (star q) = star (realQuat q) := by
  ext <;> simp [realQuat]

theorem realQuat_act (q : Quaternion ℚ) (v : Vec3 ℚ) :
    realQuat (Rotation.embed (Rotation.act q v)) =
      Rotation.embed (Rotation.act (realQuat q) (fun i => (v i : ℝ))) := by
  rw [Rotation.embed_act, Rotation.embed_act, realQuat_mul, realQuat_mul, realQuat_star]
  simp [realQuat, Rotation.embed]

theorem store?_readback {src : Shader.Vec n (Ball ℚ ℚ)} {v : Shader.Vec n (Binary F)}
    {out : Shader.Vec n (Stored F)} (h : store? src v = some out) :
    ∃ b, readBalls? out = some b ∧ ∀ i, enclose (out i) = enclose (b i) := by
  have hs (i : Fin n) : ((out i).toRat?).isSome := by
    obtain ⟨b, hb, _⟩ := Ball.withBinaryRadius?_readback (collect?_at h i)
    simp [hb]
  have hb : readBalls? out = some (fun i => ((out i).toRat?).get (hs i)) := by
    simp only [readBalls?, collect?, dite_eq_left hs]
  exact ⟨_, hb, fun i => Ball.enclose_toRat? (collect?_at hb i)⟩

theorem round?_quaternion {q : Quaternion ℚ} {out : Shader.Vec 4 (Stored F)}
    (h : round? F (Quaternion.equivTuple ℚ q) = some out) :
    ∃ b, readBalls? out = some b ∧ realQuat q ∈ (componentBall b).points dist := by
  obtain ⟨b, hb, he⟩ := store?_readback h
  exact ⟨b, hb, componentBall_mem (fun i => he i ▸ round?_sound h i)⟩

theorem toMat3?_sound {a : Shader.Vec 4 (Binary F)} {out : Mat3 (Stored F)}
    (h : toMat3? a = some out) :
    ∃ q, readQuat? a = some q ∧ Quaternion.normSq q = 1 ∧
      ∀ j i, Value.finite (Rotation.toMat3 q j i : ℚ) ∈ enclose (out j i) := by
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hu
    exact ⟨q, hq, hu, fun j => round?_sound (collect?_at h j)⟩
  · contradiction

theorem multiply?_ball {a b : Shader.Vec 4 (Binary F)} {out : Shader.Vec 4 (Stored F)}
    (h : multiply? a b = some out) :
    ∃ p q e, readQuat? a = some p ∧ readQuat? b = some q ∧ readBalls? out = some e ∧
      realQuat p * realQuat q ∈ (componentBall e).points dist := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, hm⟩ := round?_quaternion h
  exact ⟨p, q, e, hp, hq, he, realQuat_mul p q ▸ hm⟩

theorem inverse?_ball {a : Shader.Vec 4 (Binary F)} {out : Shader.Vec 4 (Stored F)}
    (h : inverse? a = some out) :
    ∃ p e, readQuat? a = some p ∧ p ≠ 0 ∧ readBalls? out = some e ∧
      (realQuat p)⁻¹ ∈ (componentBall e).points dist := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hn, rfl⟩ := (Rotation.inverse?_eq_some p q).mp hq
  obtain ⟨e, he, hm⟩ := round?_quaternion h
  exact ⟨p, e, hp, hn, he, realQuat_inv p ▸ hm⟩

theorem separated_iff (b : Shader.Vec 4 (Ball ℚ ℚ)) :
    separated b = true ↔ (componentBall b).radius < ‖(componentBall b).center‖ := by
  let q := (Quaternion.equivTuple ℚ).symm (fun i => (b i).center)
  let r := (Quaternion.equivTuple ℚ).symm (fun i => (b i).radius)
  change decide (Quaternion.normSq r < Quaternion.normSq q) = true ↔ ‖realQuat r‖ < ‖realQuat q‖
  rw [decide_eq_true_eq, ← sq_lt_sq₀ (norm_nonneg (realQuat r)) (norm_nonneg (realQuat q))]
  simp only [pow_two, ← Quaternion.normSq_eq_norm_mul_self, realQuat_normSq, Rat.cast_lt]

end Silmaril.Proofs.Numeric.Graphics.Bounds
