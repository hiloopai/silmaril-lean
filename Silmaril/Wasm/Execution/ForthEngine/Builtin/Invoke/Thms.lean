module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Preservation
public import Silmaril.Wasm.Execution.Core.Entry.Invocation.Defs
public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Invoke.Reflection

/-! # The resident word call and its store-bearing outcomes -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {n i a : Nat} {sig : Words.Signature}
  {registered : Bool} {r : Result}

theorem Contract.conforms (h : Contract P host s f.module a sig) : Conforms P host s f im a sig :=
  fun u raw run => h _ u raw (Read.cells_length ..) run

variable (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
  (local0 : 0 < f.locals.length) (fits : ∀ j < max sig.inputs sig.outputs,
    (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 j)).fits mi.pages)
  (hx : f.module.funcs[i]? = some a) (bound : Words.Bound s a sig) (hi : i < n) (hn : n < 2 ^ 32)
  (reg : registered = true → Register.Rep s f.module n true ∧ f.module.types[i]? = some sig.defined)

include hm rep local0 fits hx bound hi hn reg

/-- A single invocation satisfying its postcondition suffices for forward execution. -/
theorem steps (effect : Effect P host s f ma mi im a sig t g r) :
    Steps P host ⟨s, f, expression (invokeWord registered i sig)⟩ ⟨t, g, r.toAdmin⟩ :=
  Proofs.steps hm rep local0 fits hx bound hi hn reg effect

variable (conforms : Conforms P host s f im a sig)
include conforms

/-- At any stopped observation beyond the provider call, reflect the exact
outcome and both the final store and frame. A stuck callee is excluded. -/
theorem reaches_iff {dest : Config H} (done : Entry.Invocation.PastCall dest.code)
    (quiet : ∀ z, ¬Core.Step P host dest z) :
    Steps P host ⟨s, f, expression (invokeWord registered i sig)⟩ dest ↔
      ∃ r, Effect P host s f ma mi im a sig dest.store dest.frame r ∧ dest.code = r.toAdmin :=
  Proofs.reaches_iff hm rep local0 fits hx bound hi hn reg conforms done quiet

/-- Exact finite results for direct and registered calls. No host or
profile determinism is required. -/
theorem steps_iff :
    Steps P host ⟨s, f, expression (invokeWord registered i sig)⟩ ⟨t, g, r.toAdmin⟩ ↔
      Effect P host s f ma mi im a sig t g r :=
  Proofs.steps_iff hm rep local0 fits hx bound hi hn reg conforms

/-- The adapter cannot leave its enclosing label by a branch, return or tail call. -/
theorem exits :
    ResultExits P host 1 ⟨s, f, expression (invokeWord registered i sig)⟩ :=
  Proofs.exits hm rep local0 fits hx bound hi hn reg conforms

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke
