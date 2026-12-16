module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Operand.Thms
public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Reflection.Command
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Reflection.Inspect

/-! # Exact finite outcomes of the resident Forth command bodies

These comparisons retain the store, frame and Core result, including traps
and throws. Growth can be nondeterministic. Only a selected external leaf
requires the adapter to exit its enclosing label with a Core result.
-/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Reflection

open Core

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {s t : Store H} {f g : Frame} {ma : Nat} {mi : MemInst} {im : Image}
  {b : Bounds} {ext : Expr} {r : Result}
  (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)

include hm hr

section Commands

variable {cmd : Cmd} {args : List Cell}
  (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
  (safe : cmd.safe im args mi.pages)
  (hx : ∀ id, cmd.plan im args = .external id → ResultExits P host 1 ⟨s, f, expression ext⟩)

include ha safe hx

/-- Recover the plan outcome of the actual Core run, including its allocation choice. -/
theorem cmd_reflect (run : Steps P host ⟨s, f, expression (cmd.emit ext)⟩ ⟨t, g, r.toAdmin⟩) :
    Denotes P host s f ma mi im ext (cmd.plan im args) t g r :=
  (Proofs.cmd_reflects hm hr ha safe hx).result run

/-- The selected plan and the emitted command have exactly the same finite results. -/
theorem cmd_iff :
    Steps P host ⟨s, f, expression (cmd.emit ext)⟩ ⟨t, g, r.toAdmin⟩ ↔
      Denotes P host s f ma mi im ext (cmd.plan im args) t g r :=
  ⟨cmd_reflect hm hr ha safe hx, cmd_steps hm hr ha safe⟩

/-- Internal control cannot leave the function through a branch or return. -/
theorem cmd_exits : ResultExits P host 1 ⟨s, f, expression (cmd.emit ext)⟩ :=
  (Proofs.cmd_reflects hm hr ha safe hx).exits

end Commands

section Interpreter

variable (live : Live im mi.pages) (hb : b.valid)
  (hx : ∀ id, stepPlan b im = .external id → ResultExits P host 1 ⟨s, f, expression ext⟩)

include live hb hx

/-- Compare the whole emitted dispatch with the independent opcode lookup in `stepPlan`. -/
theorem step_iff :
    Steps P host ⟨s, f, expression (stepBody b ext)⟩ ⟨t, g, r.toAdmin⟩ ↔
      Denotes P host s f ma mi im ext (stepPlan b im) t g r :=
  ⟨(Proofs.step_reflects hm hr live hb hx).result, step_steps hm hr live hb⟩

theorem step_exits : ResultExits P host 1 ⟨s, f, expression (stepBody b ext)⟩ :=
  (Proofs.step_reflects hm hr live hb hx).exits

end Interpreter

section Inspection

theorem depth_iff : Steps P host ⟨s, f, expression depthBody⟩ ⟨t, g, r.toAdmin⟩ ↔
    t = s ∧ g = f ∧ r = .values [.i32 (im (.hdr .sp))] := by
  refine ⟨(Proofs.header_reflects .sp hm hr).result, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  exact depth_eval hm hr

theorem depth_exits : ResultExits P host 1 ⟨s, f, expression depthBody⟩ :=
  (Proofs.header_reflects .sp hm hr).exits

theorem pc_iff : Steps P host ⟨s, f, expression pcBody⟩ ⟨t, g, r.toAdmin⟩ ↔
    t = s ∧ g = f ∧ r = .values [.i32 (im (.hdr .pc))] := by
  refine ⟨(Proofs.header_reflects .pc hm hr).result, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  exact pc_eval hm hr

theorem pc_exits : ResultExits P host 1 ⟨s, f, expression pcBody⟩ :=
  (Proofs.header_reflects .pc hm hr).exits

variable {i : Cell} (live : Live im mi.pages) (ha : f.locals.take 1 = [some (.i32 i)])

include live ha

/-- Read from the top of the stack. Only an out-of-range index yields i64 minus one. -/
theorem peek_iff : Steps P host ⟨s, f, expression peekBody⟩ ⟨t, g, r.toAdmin⟩ ↔
    t = s ∧ g = f ∧ r = .values [.i64 (peekValue im i)] := by
  refine ⟨(Proofs.peek_reflects hm hr live ha).result, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  exact peek_eval hm hr live ha

theorem peek_exits : ResultExits P host 1 ⟨s, f, expression peekBody⟩ :=
  (Proofs.peek_reflects hm hr live ha).exits

end Inspection

section Basic

variable {cmd : Basic} (live : Live im mi.pages) (hb : b.valid)
  (ha : f.locals.take cmd.args.length = cmd.args.map (fun x => some (Val.i32 x)))
  (hx : ∀ id, cmd.action b im = .inl (.external id) → ResultExits P host 1 ⟨s, f, expression ext⟩)

include live hb ha hx

/-- Uniform comparison for reset, append, push, enter, peek, depth, pc and step. -/
theorem basic_iff :
    Steps P host ⟨s, f, expression (cmd.body b ext)⟩ ⟨t, g, r.toAdmin⟩ ↔
      cmd.denotes b P host s f ma mi im ext t g r :=
  ⟨(Proofs.basic_reflects hm hr live hb ha hx).result, basic_steps hm hr live hb ha⟩

/-- The exit premise for converting a bare-body comparison to an invocation comparison. -/
theorem basic_exits : ResultExits P host 1 ⟨s, f, expression (cmd.body b ext)⟩ :=
  (Proofs.basic_reflects hm hr live hb ha hx).exits

end Basic

end Silmaril.Wasm.Execution.ForthEngine.Step.Reflection
