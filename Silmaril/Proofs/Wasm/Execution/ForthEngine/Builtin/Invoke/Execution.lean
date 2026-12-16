module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Invoke.Call
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Reflection.Thms
import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Preservation

/-! Read the slice, call the provider, and commit only on normal return. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t u : Store H} {f g : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {n i a : Nat} {sig : Words.Signature}
  {registered : Bool} {r : Result}

theorem read_forced (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (fits : ∀ j < max sig.inputs sig.outputs,
      (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 j)).fits mi.pages) :
    Register.Forced P host ⟨s, f, expression (invokeWord registered i sig)⟩
      ⟨s, f, vals (args im sig) ++ expression (call registered i) ++ expression (commit sig)⟩ := by
  simpa only [args, invokeWord, expression, List.map_append, vals, List.map_nil,
    List.nil_append, List.append_assoc] using
    Read.forced (P := P) (host := host) hm rep (fun j h => fits j (Nat.lt_of_lt_of_le h (Nat.le_max_left ..)))
      [] (expression (call registered i) ++ expression (commit sig))

theorem steps (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (local0 : 0 < f.locals.length) (fits : ∀ j < max sig.inputs sig.outputs,
      (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 j)).fits mi.pages)
    (hx : f.module.funcs[i]? = some a) (bound : Words.Bound s a sig) (hi : i < n) (hn : n < 2 ^ 32)
    (reg : registered = true → Register.Rep s f.module n true ∧ f.module.types[i]? = some sig.defined)
    (effect : Effect P host s f ma mi im a sig t g r) :
    Steps P host ⟨s, f, expression (invokeWord registered i sig)⟩ ⟨t, g, r.toAdmin⟩ := by
  have prefix_ := (read_forced (P := P) (host := host) (registered := registered) (i := i) hm rep fits).steps
  have quiet : ∀ z, ¬Core.Step P host ⟨t, g, r.toAdmin⟩ z := fun _ => Core.Step.result_stuck r
  refine prefix_.trans ((call_seq_iff hx bound hi hn reg (Entry.Invocation.pastCall_result r) quiet).mpr ?_)
  cases effect with
  | values run hp len ho =>
    obtain ⟨m, hout, _, _, _, write⟩ := Commit.steps (P := P) (host := host) (returned_mem hm hp) rep
      local0 (fun j h => fits j (by omega)) len
    cases Option.some.inj (hout.symm.trans ho)
    exact ⟨_, _, run, write⟩
  | trap run _ =>
    exact ⟨_, _, run, (Entry.Invocation.continuation_iff (r := .trap) (ws := []) quiet).mpr rfl⟩
  | thrown run _ =>
    exact ⟨_, _, run, (Entry.Invocation.continuation_iff (r := .throw _) (ws := []) quiet).mpr rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Proofs
