module

import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Thms

/-! Empty, odd and large tables, unsigned IDs, and a trapping arm. -/

namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch

open Core Numerics

private def lit (n : BitVec 32) : Expr := [.intConst .i32 n]

private def arms : List Expr := [lit 11, lit 12, [.unreachable], lit 14, lit 15]

example : emit [.unreachable] [] (lit (-8)) = lit (-8) := rfl

example : (plan 5).height = 3 := by decide +kernel
example : (plan 32).height = 6 := by decide +kernel
example : (plan 255).height = 8 := by decide +kernel

variable {H : Type} (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)

example : Steps P host ⟨s, f, expression (emit (lit 0) arms (lit (-8)))⟩
    ⟨s, f, vals [.i32 11]⟩ :=
  steps (id := 0) (r := .values [.i32 11]) (by decide) .refl .refl

example : Steps P host ⟨s, f, expression (emit (lit 4) arms (lit (-8)))⟩
    ⟨s, f, vals [.i32 15]⟩ :=
  steps (id := 4) (r := .values [.i32 15]) (by decide) .refl .refl

example : Steps P host ⟨s, f, expression (emit (lit 5) arms (lit (-8)))⟩
    ⟨s, f, vals [.i32 (-8)]⟩ :=
  steps (id := 5) (r := .values [.i32 (-8)]) (by decide) .refl .refl

example : Steps P host ⟨s, f, expression (emit (lit 0xffffffff) arms (lit (-8)))⟩
    ⟨s, f, vals [.i32 (-8)]⟩ :=
  steps (id := 0xffffffff) (r := .values [.i32 (-8)]) (by decide) .refl .refl

example : Steps P host ⟨s, f, expression (emit (lit 2) arms (lit (-8)))⟩ ⟨s, f, [.trap]⟩ :=
  steps (id := 2) (r := .trap) (by decide) .refl (.single (.parametric .unreachable))

example (C : Validation.Context) :
    Validation.ExprOk C (emit (lit 1) [lit 10, lit 11, lit 12] (lit (-8))) [.i32] := by
  apply valid (fun _ _ => .instr (.numeric (.intConst .i32 1)))
  intro k _ e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact .instr (.numeric (.intConst .i32 _))

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch
