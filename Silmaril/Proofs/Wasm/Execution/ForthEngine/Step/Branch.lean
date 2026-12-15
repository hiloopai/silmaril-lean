module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Effect
import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Operand

/-! Lift a selected result through a typed Core conditional. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s s' t : Store H}
  {f f' g : Frame} {r : Result} {ty : IntType}

private theorem label_result (r : Result) :
    Core.Step P host ⟨s, f, [.label 1 [] r.toAdmin]⟩ ⟨s, f, r.toAdmin⟩ := by
  cases r with
  | values vs => exact .labelVals
  | trap => exact .trapLabel
  | throw a => exact .throwRefLabel

private theorem block_result {body : Expr}
    (h : Steps P host ⟨s, f, expression body⟩ ⟨t, g, r.toAdmin⟩) :
    Steps P host ⟨s, f, [.plain (.block (.value (.num (.int ty))) body)]⟩ ⟨t, g, r.toAdmin⟩ := by
  apply Relation.ReflTransGen.head _ ((Steps.label h).tail (label_result r))
  exact .block (vs := []) (t₁ := []) (t₂ := [.num (.int ty)]) rfl rfl

theorem branch_steps {cond yes no : Expr} {x : Cell}
    (h : EvalExpr P host s f cond s' f' [.i32 x])
    (k : Steps P host ⟨s', f', expression (if x = 0 then no else yes)⟩ ⟨t, g, r.toAdmin⟩) :
    Steps P host ⟨s, f, expression (cond ++ [.if_ (.value (.num (.int ty))) yes no])⟩
      ⟨t, g, r.toAdmin⟩ := by
  apply pre h
  by_cases zero : x = 0
  · rw [ite_eq_left zero] at k
    subst x
    exact .head Core.Step.ifFalse (block_result k)
  · rw [ite_eq_right zero] at k
    exact .head (Core.Step.ifTrue zero) (block_result k)

end Silmaril.Wasm.Execution.ForthEngine.Step.Proofs
