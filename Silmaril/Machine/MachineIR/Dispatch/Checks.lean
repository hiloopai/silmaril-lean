module

import Silmaril.Machine.MachineIR.Dispatch.Thms
import Silmaril.Machine.MachineIR.External.Thms
import Silmaril.Machine.MachineIR.Plan.Integer.Thms
import Silmaril.Machine.MachineIR.Plan.Scalar.Thms
import Silmaril.Machine.MachineIR.Plan.Vector.Thms
meta import Lean.Elab.Command

/-! The reusable backend must build without SQL clients, including through
proof imports. Use actual slices to exercise the first-success translation. -/

open Lean Elab Command in
run_cmd do
  -- The current module sees only exported dependencies of its imports.
  -- Load their private sections too, so that proof dependencies count.
  let env ← Lean.importModules (← getEnv).header.imports {}
  for name in env.header.moduleNames do
    if name.toString.toLower.contains "sql" then
      throwError "unexpected SQL dependency in the MachineIR backend: {name}"

namespace Silmaril.Machine.MachineIR.Dispatch.Checks

private def lane (bs : List X86.Byte) : Option String :=
  (fromBytes bs).map fun
    | .bir _ => "BIR"
    | .integer _ => "integer"
    | .simd _ => "vector"
    | .scalar _ => "scalar"

example : lane [0x31, 0xc0] = some "BIR" := by decide +kernel
example : lane [0xf6, 0xd8] = some "integer" := by decide +kernel
example : lane [0x66, 0x0f, 0xef, 0xc0] = some "vector" := by decide +kernel
example : lane [0xf2, 0x0f, 0x58, 0xc1] = some "scalar" := by decide +kernel
example : lane [0xf2, 0x0f] = none := by decide +kernel

example {op : Op} {p : Plan.Integer.Summary} (h : Plan.Integer.summarize op = some p) :
    op.eval = p.eval :=
  funext (Plan.Integer.summarize_sound h)

example {op : Op} {p : Plan.Vector.Summary} (h : Plan.Vector.summarize op = some p) :
    op.eval = p.eval :=
  funext (Plan.Vector.summarize_sound h)

example {op : Op} {p : Plan.Scalar.Summary} (h : Plan.Scalar.summarize? op = some p) :
    op.eval = p.eval :=
  funext (Plan.Scalar.summarize?_sound h)

example (table : Table) : step table = checkedStep (lookup table) := step_eq table

end Silmaril.Machine.MachineIR.Dispatch.Checks
