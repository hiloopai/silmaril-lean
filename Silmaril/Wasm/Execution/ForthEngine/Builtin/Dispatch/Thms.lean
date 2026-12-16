module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Defs
public import Silmaril.Wasm.Execution.Core.Step
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Dispatch.Basic
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Dispatch.Validation

/-! # Correctness and depth of inline Core dispatch -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch

open Core Numerics

theorem emit_nil (selector fallback : Expr) : emit selector [] fallback = fallback := rfl

/-- The last index denotes the fallback arm. -/
theorem plan_select (id : BitVec 32) {n : Nat} (bound : n < 2 ^ 32) :
    (plan n).select id = min id.toNat n :=
  Proofs.plan_select id bound

/-- Bounds dispatch overhead independently of the selector and arm bodies. -/
theorem plan_height (n : Nat) : (plan n).height ≤ n.log2 + 1 :=
  Proofs.plan_height n

theorem plan_height_u32 {n : Nat} (bound : n < 2 ^ 32) : (plan n).height ≤ 32 :=
  Proofs.plan_height_u32 bound

/-- Replaying a read of the selector in the same store and frame reaches the
chosen code. Its entire terminal result, store and frame are preserved. -/
theorem steps {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
    {selector fallback : Expr} {arms : List Expr} {id : BitVec 32} {r : Result}
    (bound : arms.length < 2 ^ 32)
    (read : Steps P host ⟨s, f, expression selector⟩ ⟨s, f, vals [.i32 id]⟩)
    (run : Steps P host ⟨s, f, expression (arms[id.toNat]?.getD fallback)⟩ ⟨t, g, r.toAdmin⟩) :
    Steps P host ⟨s, f, expression (emit selector arms fallback)⟩ ⟨t, g, r.toAdmin⟩ :=
  Proofs.steps bound read run

/-- Typing of a complete dispatch. Nested tests add i32 result labels to the
context, so the selector and leaves must type-check at the depths used. -/
theorem valid {C : Validation.Context} {selector fallback : Expr} {arms : List Expr}
    (read : ∀ k, k < (plan arms.length).height →
      Validation.ExprOk { C with labels := List.replicate k [.i32] ++ C.labels } selector [.i32])
    (leaves : ∀ k, k ≤ (plan arms.length).height → ∀ e ∈ fallback :: arms,
      Validation.ExprOk { C with labels := List.replicate k [.i32] ++ C.labels } e [.i32]) :
    Validation.ExprOk C (emit selector arms fallback) [.i32] :=
  Proofs.valid read leaves

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch
