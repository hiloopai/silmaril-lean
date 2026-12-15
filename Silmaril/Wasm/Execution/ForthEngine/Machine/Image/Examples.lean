module

import Silmaril.Wasm.Execution.ForthEngine.Machine.Image.Thms
meta import Silmaril.Wasm.Execution.ForthEngine.Machine.Image.Defs

/-! # Reuse live cells and recover from a fault -/

namespace Silmaril.Wasm.Execution.ForthEngine.Machine

-- Subtraction has one argument missing. A stale entry beyond SP must
-- neither satisfy the depth check nor become visible after the pop.
private meta def mem : Image :=
  let im := (Image.zero.put (.hdr .len) 2).put (.slot .op 0) Op.sub.tag
  let im := (im.put (.hdr .sp) 1).put (.slot .data 0) 7
  im.put (.slot .data 1) 88

private meta def state : State := { code := [(Op.sub.tag, 0), (Op.halt.tag, 0)], data := [7] }

#guard Step.stepPlan .growing mem = .done .underflow
#guard step .growing {} state = (state, .underflow)

-- Push the missing argument and retry at the same PC. Compare both
-- semantics at the halt, including a cell whose signed value is −1.
#guard Id.run do
  let .commit (some i) ws := (Step.pushCmd .growing).plan mem [8] | return false
  unless i == 1 do return false
  let im := Step.applyWrites mem ws
  let .commit none ws := Step.stepPlan .growing im | return false
  let out := Step.applyWrites im ws
  let t := (push .growing {} state 8).1
  let (u, status) := run .growing {} 2 t
  return status == .halt && Step.stepPlan .growing out == .done status &&
    out (.hdr .pc) == u.pc && (out (.hdr .sp)).toNat == u.data.length &&
    (out (.slot .data 0)).zeroExtend 64 == peek u 0 && peek u 0 == 0xffffffff &&
    out (.slot .data 1) == 8 && peek u 1 == -1

-- Failure at the first growth boundary maps to the same list outcome
-- regardless of the tentative writes or any inactive cells.
example {b : Bounds} {env : Env} {im : Image} {s : State} {ws : List (Loc × Cell)}
    (h : Rep im s) (hf : Fits b s) (hp : Step.stepPlan b im = .commit (some 4095) ws)
    (hg : env.need 4096 = false) : step b env s = (s, .allocation) := by
  have ok := stepPlan_agrees (env := env) h hf
  rw [hp] at ok
  rw [step, ok.refused hg]; rfl

end Silmaril.Wasm.Execution.ForthEngine.Machine
