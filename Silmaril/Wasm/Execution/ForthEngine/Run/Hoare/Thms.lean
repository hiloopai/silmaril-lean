module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Hoare.Defs
public import Silmaril.Wasm.Logic.Total.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Hoare.Functions
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Hoare.Reflection

/-!
# Safety, terminal outcomes and bounded termination

A valid specification for step suffices for safety and partial correctness.
Any completed run reflects into the call relation, including traps and
throws. Total correctness of step also gives total correctness of `run`.
-/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run
open Core Logic.Hoare Numerics Validation

variable {H : Type} {P : Profile} {host : HostSemantics H}
variable {ready : Store H → Prop} {call : Store H → Store H → Result → Prop}
variable {step : FuncIdx} {addr : Nat} {mod : ModuleInst}
variable {s t : Store H} {g : Frame} {r : Result}

/-! ## Function bodies -/

/-- After a status reply, testing it always terminates, independently of the callee. -/
theorem poll_test_twp {f : Frame} {scratch : LocalIdx} {back : LabelIdx} {x : BitVec 32}
    {Q : Logic.Core.Post H} (hx : scratch.toNat < f.locals.length)
    (more : x = 0 → Q s (f.setLocal scratch (.i32 x)) (.br back.toNat []))
    (stop : x ≠ 0 → Q s (f.setLocal scratch (.i32 x)) (.normal [.i32 x])) :
    TWP P host s f (vals [.i32 x] ++ expression
      [.localTee scratch, .intTestOp .i32 .eqz, .brIf back, .localGet scratch]) Q :=
  Proofs.Every.test hx more stop

theorem run_hwp (bind : StepBinding ready mod step addr)
    (valid : FSpecValid P host addr (stepSpec ready call)) (hs : ready s) (fuel : BitVec 32) :
    HWP P host s (Frame.forCall mod [.i32 fuel] [i32]) (expression (runBody step))
      (fun t _ => runnerPost call (some fuel.toNat) s t) :=
  Proofs.Every.run (mode := .part) bind valid hs fuel

theorem drive_hwp (bind : StepBinding ready mod step addr)
    (valid : FSpecValid P host addr (stepSpec ready call)) (hs : ready s) :
    HWP P host s (Frame.forCall mod [] [i32]) (expression (driveBody step))
      (fun t _ => runnerPost call none s t) :=
  Proofs.Every.drive bind valid hs

/-- The unsigned fuel decreases on each back edge. Step itself must also terminate. -/
theorem run_twp (bind : StepBinding ready mod step addr)
    (valid : TFSpecAt P host addr (stepSpec ready call)) (hs : ready s) (fuel : BitVec 32) :
    TWP P host s (Frame.forCall mod [.i32 fuel] [i32]) (expression (runBody step))
      (fun t _ => runnerPost call (some fuel.toNat) s t) :=
  Proofs.Every.run (mode := .total) bind valid hs fuel

theorem run_terminates (bind : StepBinding ready mod step addr)
    (valid : TFSpecAt P host addr (stepSpec ready call)) (hs : ready s) (fuel : BitVec 32) :
    ¬ Diverges P host ⟨s, Frame.forCall mod [.i32 fuel] [i32], expression (runBody step)⟩ :=
  twp_terminates (run_twp bind valid hs fuel)

theorem run_reflects (bind : StepBinding ready mod step addr)
    (valid : FSpecValid P host addr (stepSpec ready call)) (hs : ready s) {fuel : BitVec 32}
    (h : Steps P host ⟨s, Frame.forCall mod [.i32 fuel] [i32], expression (runBody step)⟩
      ⟨t, g, r.toAdmin⟩) :
    ∃ k, Executes call (some fuel.toNat) k s t r :=
  Proofs.Every.reflects (run_hwp bind valid hs fuel) h

theorem drive_reflects (bind : StepBinding ready mod step addr)
    (valid : FSpecValid P host addr (stepSpec ready call)) (hs : ready s)
    (h : Steps P host ⟨s, Frame.forCall mod [] [i32], expression (driveBody step)⟩ ⟨t, g, r.toAdmin⟩) :
    ∃ k, Executes call none k s t r :=
  Proofs.Every.reflects (drive_hwp bind valid hs) h

/-! ## Installed Wasm functions -/

variable {a : Nat} {fi : FuncInst H} {ty : TypeIdx}

theorem run_valid (bind : StepBinding ready fi.module step addr)
    (valid : FSpecValid P host addr (stepSpec ready call))
    (code : fi.code = .wasm (runFunc ty step))
    (sig : Expand fi.type (.func (.cons .i32 .nil) (.cons .i32 .nil))) :
    FSpecValid P host a (runSpec ready call a fi) :=
  Proofs.Every.runValid (mode := .part) bind valid code sig

theorem drive_valid (bind : StepBinding ready fi.module step addr)
    (valid : FSpecValid P host addr (stepSpec ready call))
    (code : fi.code = .wasm (driveFunc ty step))
    (sig : Expand fi.type (.func .nil (.cons .i32 .nil))) :
    FSpecValid P host a (driveSpec ready call a fi) :=
  Proofs.Every.driveValid bind valid code sig

theorem run_total (bind : StepBinding ready fi.module step addr)
    (valid : TFSpecAt P host addr (stepSpec ready call))
    (code : fi.code = .wasm (runFunc ty step))
    (sig : Expand fi.type (.func (.cons .i32 .nil) (.cons .i32 .nil))) :
    TFSpecAt P host a (runSpec ready call a fi) :=
  Proofs.Every.runValid (mode := .total) bind valid code sig

theorem run_invoke_reflects (valid : FSpecValid P host a (runSpec ready call a fi))
    (lookup : s.funcs[a]? = some fi) (hs : ready s) {fuel : BitVec 32}
    (h : Steps P host (invoke s a [.i32 fuel]) ⟨t, g, r.toAdmin⟩) :
    ∃ k, Executes call (some fuel.toNat) k s t r :=
  Proofs.Every.runInvoke valid lookup hs h

theorem drive_invoke_reflects (valid : FSpecValid P host a (driveSpec ready call a fi))
    (lookup : s.funcs[a]? = some fi) (hs : ready s)
    (h : Steps P host (invoke s a []) ⟨t, g, r.toAdmin⟩) :
    ∃ k, Executes call none k s t r :=
  Proofs.Every.invokeReflects valid ⟨lookup, hs, rfl⟩ (fun _ _ h => h) h

theorem run_invoke_terminates (valid : TFSpecAt P host a (runSpec ready call a fi))
    (lookup : s.funcs[a]? = some fi) (hs : ready s) (fuel : BitVec 32) :
    ¬ Diverges P host (invoke s a [.i32 fuel]) :=
  valid.invoke_terminates ⟨lookup, hs, fuel, rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Run
