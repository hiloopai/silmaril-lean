module

public import Silmaril.Numeric.Graphics.Bounds.Defs
public import Silmaril.Numeric.Graphics.Rotation.Thms
public import Silmaril.Numeric.Approx.Ball.Binary.Thms
import Silmaril.Proofs.Numeric.Graphics.Bounds.Laws

/-! # Finite input, outward rounding and quaternion perturbation guarantees -/

public section

namespace Silmaril.Numeric.Graphics.Bounds

open Shader Approx Ieee754

variable {F : Std.Interchange} {n c r : Nat}

theorem collect?_at {α : Type*} {f : Shader.Vec n (Option α)} {v : Shader.Vec n α}
    (h : collect? f = some v) (i : Fin n) : f i = some (v i) :=
  Proofs.Numeric.Graphics.Bounds.collect?_at h i

theorem read?_sound {v : Shader.Vec n (Binary F)} {x : Shader.Vec n ℚ}
    (h : read? v = some x) (i : Fin n) : toValue (v i) = Value.finite (x i) :=
  Proofs.Numeric.Graphics.Bounds.read?_sound h i

theorem readQuat?_sound {v : Shader.Vec 4 (Binary F)} {q : Quaternion ℚ}
    (h : readQuat? v = some q) (i : Fin 4) :
    toValue (v i) = Value.finite (Quaternion.equivTuple ℚ q i) :=
  Proofs.Numeric.Graphics.Bounds.readQuat?_sound h i

theorem store?_sound {src : Shader.Vec n (Ball ℚ ℚ)} {v : Shader.Vec n (Binary F)}
    {out : Shader.Vec n (Stored F)} (h : store? src v = some out) (i : Fin n) :
    (out i).center = v i ∧ enclose (src i) ⊆ enclose (out i) :=
  Proofs.Numeric.Graphics.Bounds.store?_sound h i

theorem round?_center {x : Shader.Vec n ℚ} {out : Shader.Vec n (Stored F)}
    (h : round? F x = some out) (i : Fin n) :
    (out i).center = (Binary.ofRatWith .nearestTiesToEven (x i)).value :=
  (store?_sound h i).1

theorem round?_sound {x : Shader.Vec n ℚ} {out : Shader.Vec n (Stored F)}
    (h : round? F x = some out) (i : Fin n) :
    Value.finite (x i) ∈ enclose (out i) :=
  Proofs.Numeric.Graphics.Bounds.round?_sound h i

theorem multiply?_sound {a b : Shader.Vec 4 (Binary F)} {out : Shader.Vec 4 (Stored F)}
    (h : multiply? a b = some out) :
    ∃ p q, readQuat? a = some p ∧ readQuat? b = some q ∧
      ∀ i, Value.finite (Quaternion.equivTuple ℚ (p * q) i) ∈ enclose (out i) :=
  Proofs.Numeric.Graphics.Bounds.multiply?_sound h

theorem inverse?_sound {a : Shader.Vec 4 (Binary F)} {out : Shader.Vec 4 (Stored F)}
    (h : inverse? a = some out) :
    ∃ p, readQuat? a = some p ∧ p ≠ 0 ∧
      ∀ i, Value.finite (Quaternion.equivTuple ℚ p⁻¹ i) ∈ enclose (out i) :=
  Proofs.Numeric.Graphics.Bounds.inverse?_sound h

theorem rotate?_sound {a : Shader.Vec 4 (Binary F)} {v : Vec3 (Binary F)} {out : Vec3 (Stored F)}
    (h : rotate? a v = some out) :
    ∃ q x, readQuat? a = some q ∧ read? v = some x ∧ Quaternion.normSq q = 1 ∧
      ∀ i, Value.finite (mulVec (Rotation.toMat3 q) x i : ℚ) ∈ enclose (out i) :=
  Proofs.Numeric.Graphics.Bounds.rotate?_sound h

theorem mulVec?_sound {A : Mat c r (Binary F)} {v : Shader.Vec c (Binary F)}
    {out : Shader.Vec r (Stored F)} (h : mulVec? A v = some out) :
    ∃ M x, (∀ j, read? (A j) = some (M j)) ∧ read? v = some x ∧
      ∀ i, (out i).center = orderedMulVec A v i ∧
        Value.finite (mulVec M x i : ℚ) ∈ enclose (out i) :=
  Proofs.Numeric.Graphics.Bounds.mulVec?_sound h

theorem actionBall_mem {a b : QBall} {q : Quaternion ℝ} {v : Vec3 ℝ}
    (hq : q ∈ a.points dist) (hv : Rotation.embed v ∈ b.points dist) :
    Rotation.embed (Rotation.act q v) ∈ (actionBall a b).points dist :=
  Proofs.Numeric.Graphics.Bounds.actionBall_mem hq hv

theorem inverseBall_mem {a : QBall} {q : Quaternion ℝ}
    (hq : q ∈ a.points dist) (h : a.radius < ‖a.center‖) :
    q ≠ 0 ∧ q⁻¹ ∈ (inverseBall a).points dist :=
  Proofs.Numeric.Graphics.Bounds.inverseBall_mem hq h

theorem realQuat_mul (p q : Quaternion ℚ) : realQuat (p * q) = realQuat p * realQuat q :=
  Proofs.Numeric.Graphics.Bounds.realQuat_mul p q

theorem realQuat_normSq (q : Quaternion ℚ) :
    Quaternion.normSq (realQuat q) = (Quaternion.normSq q : ℚ) :=
  Proofs.Numeric.Graphics.Bounds.realQuat_normSq q

theorem realQuat_inv (q : Quaternion ℚ) : realQuat q⁻¹ = (realQuat q)⁻¹ :=
  Proofs.Numeric.Graphics.Bounds.realQuat_inv q

theorem componentBall_mem {q : Quaternion ℚ} {b : Shader.Vec 4 (Ball ℚ ℚ)}
    (h : ∀ i, Value.finite (Quaternion.equivTuple ℚ q i) ∈ enclose (b i)) :
    realQuat q ∈ (componentBall b).points dist :=
  Proofs.Numeric.Graphics.Bounds.componentBall_mem h

theorem realQuat_star (q : Quaternion ℚ) : realQuat (star q) = star (realQuat q) :=
  Proofs.Numeric.Graphics.Bounds.realQuat_star q

theorem realQuat_act (q : Quaternion ℚ) (v : Vec3 ℚ) :
    realQuat (Rotation.embed (Rotation.act q v)) =
      Rotation.embed (Rotation.act (realQuat q) (fun i => (v i : ℝ))) :=
  Proofs.Numeric.Graphics.Bounds.realQuat_act q v

theorem store?_readback {src : Shader.Vec n (Ball ℚ ℚ)} {v : Shader.Vec n (Binary F)}
    {out : Shader.Vec n (Stored F)} (h : store? src v = some out) :
    ∃ b, readBalls? out = some b ∧ ∀ i, enclose (out i) = enclose (b i) :=
  Proofs.Numeric.Graphics.Bounds.store?_readback h

theorem round?_quaternion {q : Quaternion ℚ} {out : Shader.Vec 4 (Stored F)}
    (h : round? F (Quaternion.equivTuple ℚ q) = some out) :
    ∃ b, readBalls? out = some b ∧ realQuat q ∈ (componentBall b).points dist :=
  Proofs.Numeric.Graphics.Bounds.round?_quaternion h

theorem toMat3?_sound {a : Shader.Vec 4 (Binary F)} {out : Mat3 (Stored F)}
    (h : toMat3? a = some out) :
    ∃ q, readQuat? a = some q ∧ Quaternion.normSq q = 1 ∧
      ∀ j i, Value.finite (Rotation.toMat3 q j i : ℚ) ∈ enclose (out j i) :=
  Proofs.Numeric.Graphics.Bounds.toMat3?_sound h

theorem multiply?_ball {a b : Shader.Vec 4 (Binary F)} {out : Shader.Vec 4 (Stored F)}
    (h : multiply? a b = some out) :
    ∃ p q e, readQuat? a = some p ∧ readQuat? b = some q ∧ readBalls? out = some e ∧
      realQuat p * realQuat q ∈ (componentBall e).points dist :=
  Proofs.Numeric.Graphics.Bounds.multiply?_ball h

theorem inverse?_ball {a : Shader.Vec 4 (Binary F)} {out : Shader.Vec 4 (Stored F)}
    (h : inverse? a = some out) :
    ∃ p e, readQuat? a = some p ∧ p ≠ 0 ∧ readBalls? out = some e ∧
      (realQuat p)⁻¹ ∈ (componentBall e).points dist :=
  Proofs.Numeric.Graphics.Bounds.inverse?_ball h

theorem separated_iff (b : Shader.Vec 4 (Ball ℚ ℚ)) :
    separated b = true ↔ (componentBall b).radius < ‖(componentBall b).center‖ :=
  Proofs.Numeric.Graphics.Bounds.separated_iff b

end Silmaril.Numeric.Graphics.Bounds
