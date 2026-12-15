module

import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Core
import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms
import Silmaril.Wasm.Execution.ForthEngine.Words.Thms

/-! Source executions with the signed Wasm dictionary and a deeper stack cell. -/

namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Source

open Core Numerics

private def bounds : Bounds := ⟨1, 3, 0⟩

private def start (divisor : Cell) : Machine.State :=
  { code := [(Op.builtin.tag, 2)], data := [divisor, -13, 71] }

private def req (divisor : Cell) : Machine.Request := ⟨2, [-13, divisor], 2, [71]⟩

private def store (mi : MemInst) : Store Nat := Providers.store .signed { mems := [mi] }

private def frame : Frame :=
  { module := { funcs := Providers.addresses 0, mems := [0] }, locals := [some (.i32 0)] }

variable (P : Profile) (host : HostSemantics Nat) (mi : MemInst)

/-- An uninitialized slot takes precedence over input and output checks. -/
example : Machine.preflight ⟨0, 0, 0⟩ (env Providers.table false mi none) {} 2 =
    .error .unavailable := rfl

example : Machine.preflight ⟨0, 0, 0⟩ (env Providers.table true mi none) {} 2 =
    .error .underflow := rfl

example : Machine.preflight bounds (env Providers.table true mi none) (start 5) 0 =
    .error .dataLimit := rfl

/-- Pushing word-max at the page boundary requires a second page. -/
example (h : mi.pages = 1) (q : Machine.State) (depth : q.data.length = 4095) :
    Machine.preflight .growing (env Providers.table true mi none) q 0 = .error .allocation := by
  simp only [Machine.preflight, env, show arity Providers.table true 0 = some (0, 1) from rfl,
    h, depth]
  rfl

private theorem provider {divisor : Cell} {r : Result}
    (spec : Providers.Word.divmod.spec? .signed [-13, divisor] = some r) :
    returns P host ((store mi).setMem 0 mi) frame 2 [-13, divisor] (store mi) r :=
  ⟨2, rfl, ⟨Providers.invoke_steps ((Providers.installed .signed { mems := [mi] }) .divmod) spec,
    rfl⟩, Words.Preserves.refl _ _⟩

example : Executes P host (store mi) frame 0 mi bounds Providers.table true
    (start 0) 2 (store mi) frame (start 0) (max mi.pages 1) .trap :=
  of_trap (req := req 0) (next := mi) rfl rfl (provider P host mi rfl)

/-- No assumption about the success of byte writes or a Lean handler. -/
example {im : Image} (h : Machine.Rep im (start 5)) (rep : Memory.Rep mi im)
    (live : Step.Live im mi.pages) :
    ∃ m, Executes P host (store mi) frame 0 mi bounds Providers.table true (start 5) 2
      ((store mi).setMem 0 m) (Write.applyFrame frame [-2, -3])
      ((start 5).next [-2, -3, 71]) (max mi.pages 1) (.values [.i32 0]) :=
  of_values (req := req 5) (next := mi) (ys := [-2, -3]) (by unfold Bounds.valid; decide) h
    (by unfold Machine.Fits; decide) rep live rfl rfl (provider P host mi (by decide +kernel)) rfl

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Source
