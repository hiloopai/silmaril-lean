module

public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Operand.Thms
import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Structured.Thms
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Wasm.Behaviour.Refinement.Interpreter

/-! Reverse execution through the one-result labels used by the command emitter. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs

open Core

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {src : Config H} {t : Store H} {g : Frame} {r : Result}
  {post : Store H → Frame → Result → Prop}

/-- Follow the actual store and frame through every reachable label exit. -/
@[expose] def Reflects (P : Numerics.Profile) (host : HostSemantics H) (src : Config H)
    (post : Store H → Frame → Result → Prop) : Prop :=
  ∀ ⦃t g code out⦄, Steps P host src ⟨t, g, code⟩ → LabelExit 1 [] code out →
    ∃ r : Result, code = r.toAdmin ∧ post t g r

theorem Reflects.exits (h : Reflects P host src post) : ResultExits P host 1 src := by
  rintro ⟨_, _, _⟩ _ run exit
  obtain ⟨r, eq, _⟩ := h run exit
  exact ⟨r, eq⟩

theorem Reflects.result (h : Reflects P host src post)
    (run : Steps P host src ⟨t, g, r.toAdmin⟩) : post t g r := by
  obtain ⟨q, eq, hq⟩ := h run (LabelExit.result r)
  have hcode := congrArg SingleThreaded.Exec.codeOutcome? eq
  simp only [SingleThreaded.Exec.BehaviourRefinement.codeOutcome?_toAdmin, Option.some.injEq] at hcode
  exact hcode ▸ hq

theorem Reflects.of_forced (path : Register.Forced P host src ⟨t, g, r.toAdmin⟩)
    (h : post t g r) : Reflects P host src post := by
  intro u f code out run exit
  have eq := (path.ends (fun _ => Step.result_stuck r) (Abstract.labelExit_stuck exit)).mp run
  cases eq
  exact ⟨r, rfl, h⟩

variable {s : Store H} {f : Frame} {width : IntType} {k : BitVec 32} {yes no : Expr}

theorem Reflects.select
    (arm : Reflects P host ⟨s, f, expression (if k = 0 then no else yes)⟩ post) :
    Reflects P host
      ⟨s, f, vals [.i32 k] ++ [.plain (.if_ (.value (.num (.int width))) yes no)]⟩ post := by
  intro u F code out run exit
  obtain ⟨b, body, lab⟩ := (Inversion.Structured.if_iff (args := []) (ps := [])
    (rs := [.num (.int width)]) rfl rfl exit).mp run
  obtain ⟨q, rfl, h⟩ := arm body lab
  exact ⟨q, lab.of_result, h⟩

theorem Reflects.prepend {dest : Config H} (pre : Register.Forced P host src dest)
    (tail : Reflects P host dest post) : Reflects P host src post := by
  intro t g code out run exit
  exact tail ((pre.reaches (Abstract.labelExit_stuck exit)).mp run) exit

theorem Reflects.comparison {op : Rel} {x y : Term} {ma : Nat} {mi : MemInst}
    {im : Image} {args : List Cell}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (ha : f.locals.take args.length = args.map (fun a => some (Val.i32 a)))
    (hx : x.safe im args mi.pages) (hy : y.safe im args mi.pages)
    (arm : Reflects P host
      ⟨s, f, expression (if op.test (x.eval im args) (y.eval im args) then yes else no)⟩ post) :
    Reflects P host
      ⟨s, f, expression (compare op x y ++ [.if_ (.value (.num (.int width))) yes no])⟩ post := by
  rw [expression, List.map_append]
  apply Reflects.prepend (compare_forced (vs := []) op hm hr.positive hr.limit
    (fun _ => hr.load) ha hx hy)
  apply Reflects.select
  cases he : op.test (x.eval im args) (y.eval im args) <;> rw [he] at arm <;> exact arm

end Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs
