module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Run.Reduction.Thms
public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reflection.Finite

/-! # Exact store-bearing semantics for bounded and unlimited Core loops -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run

open Core Numerics Validation

variable {H : Type} {P : Profile} {host : HostSemantics H} {ready : Store H → Prop}
  {mi : ModuleInst} {idx : FuncIdx} {addr : Nat} {s t : Store H} {r : Result} {fuel : BitVec 32}

theorem StepOK.next (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (h : Invoked P host addr s t (status 0)) : ready t :=
  Proofs.readyNext ok hs h

theorem stepCall_iff (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    StepCall P host mi idx s t r ↔ Invoked P host addr s t r :=
  Proofs.callIff ok hs

/-- Branches stay within the loop. The enclosing function label can
only receive a result. -/
theorem run_exits (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    ResultExits P host 1 (runStart mi idx s fuel) :=
  Proofs.runExits ok hs

theorem drive_exits (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    ResultExits P host 1 (driveStart mi idx s) :=
  Proofs.driveExits ok hs

theorem run_steps_iff (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    (∃ g, Steps P host (runStart mi idx s fuel) ⟨t, g, r.toAdmin⟩) ↔
      ∃ k, Executes (Invoked P host addr) (some fuel.toNat) k s t r :=
  Proofs.runIff ok hs

theorem drive_steps_iff (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    (∃ g, Steps P host (driveStart mi idx s) ⟨t, g, r.toAdmin⟩) ↔
      ∃ k, Executes (Invoked P host addr) none k s t r :=
  Proofs.driveIff ok hs

variable {a : Nat} {fi : FuncInst H} {ty : TypeIdx}

/-- Entry requires the wrapper in this store. Each zero reply must preserve
the step binding, even when the host or a growth oracle is nondeterministic. -/
theorem run_invoke_iff (ok : StepOK P host fi.module idx addr ready) (hs : ready s)
    (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm (runFunc ty idx))
    (sig : Expand fi.type (.func (.cons .i32 .nil) (.cons .i32 .nil))) :
    Entry.Finishes P host (invoke s a [.i32 fuel]) ⟨t, {}, r.toAdmin⟩ r ↔
      ∃ k, Executes (Invoked P host addr) (some fuel.toNat) k s t r :=
  Proofs.runInvokeIff ok hs lookup code sig

/-- Every finite unlimited run has a finite call count and a stopping
result. There is no termination assumption on other possible runs. -/
theorem drive_invoke_iff (ok : StepOK P host fi.module idx addr ready) (hs : ready s)
    (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm (driveFunc ty idx))
    (sig : Expand fi.type (.func .nil (.cons .i32 .nil))) :
    Entry.Finishes P host (invoke s a []) ⟨t, {}, r.toAdmin⟩ r ↔
      ∃ k, Executes (Invoked P host addr) none k s t r :=
  Proofs.driveInvokeIff ok hs lookup code sig

end Silmaril.Wasm.Execution.ForthEngine.Run
