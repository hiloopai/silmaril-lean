module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Run.Reduction.Thms
public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reflection.Infinite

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
theorem run_finishes_iff {final : Config H} (ok : StepOK P host fi.module idx addr ready) (hs : ready s)
    (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm (runFunc ty idx))
    (sig : Expand fi.type (.func (.cons .i32 .nil) (.cons .i32 .nil))) :
    Entry.Finishes P host (invoke s a [.i32 fuel]) final r ↔
      final.frame = {} ∧ final.code = r.toAdmin ∧
        ∃ k, Executes (Invoked P host addr) (some fuel.toNat) k s final.store r :=
  Proofs.runFinishesIff ok hs lookup code sig

/-- Every finite unlimited run has a finite call count and a stopping
result. There is no termination assumption on other possible runs. -/
theorem drive_finishes_iff {final : Config H} (ok : StepOK P host fi.module idx addr ready) (hs : ready s)
    (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm (driveFunc ty idx))
    (sig : Expand fi.type (.func .nil (.cons .i32 .nil))) :
    Entry.Finishes P host (invoke s a []) final r ↔
      final.frame = {} ∧ final.code = r.toAdmin ∧
        ∃ k, Executes (Invoked P host addr) none k s final.store r :=
  Proofs.driveFinishesIff ok hs lookup code sig

/-! ## Invocations with the canonical final configuration -/

theorem run_invoke_iff (ok : StepOK P host fi.module idx addr ready) (hs : ready s)
    (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm (runFunc ty idx))
    (sig : Expand fi.type (.func (.cons .i32 .nil) (.cons .i32 .nil))) :
    Entry.Finishes P host (invoke s a [.i32 fuel]) ⟨t, {}, r.toAdmin⟩ r ↔
      ∃ k, Executes (Invoked P host addr) (some fuel.toNat) k s t r :=
  (run_finishes_iff ok hs lookup code sig).trans ⟨fun h => h.2.2, fun h => ⟨rfl, rfl, h⟩⟩

theorem drive_invoke_iff (ok : StepOK P host fi.module idx addr ready) (hs : ready s)
    (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm (driveFunc ty idx))
    (sig : Expand fi.type (.func .nil (.cons .i32 .nil))) :
    Entry.Finishes P host (invoke s a []) ⟨t, {}, r.toAdmin⟩ r ↔
      ∃ k, Executes (Invoked P host addr) none k s t r :=
  (drive_finishes_iff ok hs lookup code sig).trans ⟨fun h => h.2.2, fun h => ⟨rfl, rfl, h⟩⟩

/-! ## Infinite executions -/

/-- Fuel bounds calls, but allows waiting forever in a call made before exhaustion. -/
theorem run_diverges_iff (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    Diverges P host (runStart mi idx s fuel) ↔
      ∃ k, k < fuel.toNat ∧ ReachesDivergentCall P host addr k s :=
  Proofs.runDivIff ok hs

/-- The unbounded loop has one further way to diverge. It can follow a
coherent infinite sequence of completed zero-status calls. -/
theorem drive_diverges_iff (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    Diverges P host (driveStart mi idx s) ↔
      (∃ k, ReachesDivergentCall P host addr k s) ∨
        InfiniteTrace (fun u v => Invoked P host addr u v (status 0)) s :=
  Proofs.driveDivIff ok hs

theorem run_invoke_diverges_iff (ok : StepOK P host fi.module idx addr ready) (hs : ready s)
    (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm (runFunc ty idx))
    (sig : Expand fi.type (.func (.cons .i32 .nil) (.cons .i32 .nil))) :
    Diverges P host (invoke s a [.i32 fuel]) ↔
      ∃ k, k < fuel.toNat ∧ ReachesDivergentCall P host addr k s :=
  (Proofs.invoke_div_iff lookup code sig rfl (run_exits ok hs)).trans (run_diverges_iff ok hs)

theorem drive_invoke_diverges_iff (ok : StepOK P host fi.module idx addr ready) (hs : ready s)
    (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm (driveFunc ty idx))
    (sig : Expand fi.type (.func .nil (.cons .i32 .nil))) :
    Diverges P host (invoke s a []) ↔
      (∃ k, ReachesDivergentCall P host addr k s) ∨
        InfiniteTrace (fun u v => Invoked P host addr u v (status 0)) s :=
  (Proofs.invoke_div_iff lookup code sig rfl (drive_exits ok hs)).trans (drive_diverges_iff ok hs)

end Silmaril.Wasm.Execution.ForthEngine.Run
