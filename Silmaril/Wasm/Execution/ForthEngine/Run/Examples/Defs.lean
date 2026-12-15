module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Spec
public import Silmaril.Wasm.Binary.Core.Decode
public import Silmaril.Wasm.SingleThreaded.Exec.CheckedRun
public import Silmaril.Wasm.SingleThreaded.Exec.InvokeRun

/-! # A closed stateful module using both run wrappers -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Examples

open Core SingleThreaded

/-- Increment the global on every call. The first two calls return zero,
the third returns one, the fourth returns −3 and the fifth traps. -/
def step : Func :=
  ⟨⟨0⟩, [],
    [.globalGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .add, .globalSet ⟨0⟩,
     .globalGet ⟨0⟩, .intConst .i32 4, .intRelOp .i32 (.gt .unsigned),
     .if_ .empty [.unreachable] [],
     .intConst .i32 (-3), .globalGet ⟨0⟩, .intConst .i32 3, .intRelOp .i32 .eq,
     .globalGet ⟨0⟩, .intConst .i32 4, .intRelOp .i32 .eq, .select none]⟩

def fixture : Wasm.Module where
  types := [⟨[⟨true, [], .func ⟨[], [i32]⟩⟩]⟩, ⟨[⟨true, [], .func ⟨[i32], [i32]⟩⟩]⟩]
  funcs := [step, runFunc ⟨1⟩ ⟨0⟩, driveFunc ⟨0⟩ ⟨0⟩]
  globals := [⟨⟨.var, i32⟩, [.intConst .i32 0]⟩]
  exports := [⟨"run", .func ⟨1⟩⟩, ⟨"drive", .func ⟨2⟩⟩, ⟨"ticks", .global ⟨0⟩⟩]

def fixtureType : Validation.CModuleType :=
  let val : Validation.CValType := .num (.int .i32)
  let fn := fun params : List Validation.CValType =>
    Validation.Ty.defn (.group (.cons (.sub true .nil
      (.func (Validation.Ty.ofList params) (.cons val .nil))) .nil)) 0
  ⟨[], [.func (fn [val]), .func (fn []), .global ⟨.var, val⟩]⟩

/-- Standalone Core binary (143 bytes), SHA-256
`932a5b65385ee27e28ec7379a5b7bba11b02a528ae733fbb8b49237962415736`. -/
def bytes : ByteArray := ⟨#[
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
  0x01, 0x0a, 0x02, 0x60, 0x00, 0x01, 0x7f, 0x60, 0x01, 0x7f, 0x01, 0x7f,
  0x03, 0x04, 0x03, 0x00, 0x01, 0x00,
  0x06, 0x06, 0x01, 0x7f, 0x01, 0x41, 0x00, 0x0b,
  0x07, 0x17, 0x03, 0x03, 0x72, 0x75, 0x6e, 0x00, 0x01, 0x05, 0x64, 0x72, 0x69, 0x76, 0x65, 0x00,
  0x02, 0x05, 0x74, 0x69, 0x63, 0x6b, 0x73, 0x03, 0x00,
  0x0a, 0x52, 0x03,
  -- Function 0 (step)
  0x1f, 0x00, 0x23, 0x00, 0x41, 0x01, 0x6a, 0x24, 0x00, 0x23, 0x00, 0x41, 0x04, 0x4b, 0x04, 0x40,
  0x00, 0x0b, 0x41, 0x7d, 0x23, 0x00, 0x41, 0x03, 0x46, 0x23, 0x00, 0x41, 0x04, 0x46, 0x1b, 0x0b,
  -- Function 1 (run)
  0x1f, 0x01, 0x01, 0x7f, 0x03, 0x7f, 0x20, 0x00, 0x04, 0x7f, 0x20, 0x00, 0x41, 0x01, 0x6b, 0x21,
  0x00, 0x10, 0x00, 0x22, 0x01, 0x45, 0x0d, 0x01, 0x20, 0x01, 0x05, 0x41, 0x00, 0x0b, 0x0b, 0x0b,
  -- Function 2 (drive)
  0x10, 0x01, 0x01, 0x7f, 0x03, 0x7f, 0x10, 0x00, 0x22, 0x00, 0x45, 0x0d, 0x00, 0x20, 0x00, 0x0b,
  0x0b
]⟩

/-- Decode and instantiate once, then invoke the named exports. Retain each
outcome and the counter in the resulting store, including on trap.
The interpreter gets 256 Core transitions per call, independently of
the budget passed to the Wasm `run` function. -/
def probe (calls : List (String × List Val)) : Option (List (Result × BitVec 32)) := do
  let m ← Binary.Core.decode? bytes
  let some (init, true, some (.values [])) :=
    Exec.runChecked? neverFail 16 ({} : Store Empty) m [] | none
  let counter ← init.frame.module.globals[0]?
  let mut store := init.store
  let mut observations := []
  for (name, args) in calls do
    let e ← init.frame.module.exports.find? (·.name = name)
    let .func addr := e.addr | none
    let some (stop, true, some result) := Exec.runInvoke? neverFail 256 store addr args | none
    store := stop.store
    let g ← store.globals[counter]?
    let .i32 ticks := g.value | none
    observations := (result, ticks) :: observations
  return observations.reverse

end Silmaril.Wasm.Execution.ForthEngine.Run.Examples
