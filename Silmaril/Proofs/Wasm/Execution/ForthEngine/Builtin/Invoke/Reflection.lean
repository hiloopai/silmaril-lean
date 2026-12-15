module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Invoke.Execution
public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Preservation
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Reflection
import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Wasm.Behaviour.Refinement.Interpreter

/-! Reflect every irreducible observation beyond the current provider call. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {n i a : Nat} {sig : Words.Signature}
  {registered : Bool} {r : Result}

variable (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
  (local0 : 0 < f.locals.length) (fits : ∀ j < max sig.inputs sig.outputs,
    (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 j)).fits mi.pages)
  (hx : f.module.funcs[i]? = some a) (bound : Words.Bound s a sig) (hi : i < n) (hn : n < 2 ^ 32)
  (reg : registered = true → Register.Rep s f.module n true ∧ f.module.types[i]? = some sig.defined)
  (conforms : Conforms P host s f im a sig)

include hm rep local0 fits hx bound hi hn reg conforms

theorem reaches_iff {dest : Config H} (done : Entry.Invocation.PastCall dest.code)
    (quiet : ∀ z, ¬Core.Step P host dest z) :
    Steps P host ⟨s, f, expression (invokeWord registered i sig)⟩ dest ↔
      ∃ r, Effect P host s f ma mi im a sig dest.store dest.frame r ∧ dest.code = r.toAdmin := by
  constructor
  · intro run
    have read := read_forced (P := P) (host := host) (registered := registered) (i := i) hm rep fits
    obtain ⟨u, raw, ran, cont⟩ := (call_seq_iff hx bound hi hn reg done quiet).mp
      ((read.reaches quiet).mp run)
    obtain ⟨hp, shape⟩ := conforms u raw ran
    have finish := (Entry.Invocation.continuation_iff (ws := []) (r := raw) quiet).mp cont
    cases raw with
    | values vs =>
      obtain ⟨ys, rfl, len⟩ := shape vs rfl
      have mem := returned_mem hm hp
      have space : ∀ j < ys.length, (Loc.slot .data
          (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 j)).fits mi.pages :=
        fun j h => fits j (by omega)
      obtain ⟨out, ho, _⟩ := Commit.steps (P := P) (host := host) mem rep local0 space len
      have commit_ := Commit.forced (P := P) (host := host) (vs := []) (rest := []) mem rep local0 space len ho
      simp only [show vals [] = [] from rfl, List.nil_append, List.append_nil] at commit_
      have he : dest = ⟨u.setMem ma out, Write.applyFrame f ys, vals [.i32 0]⟩ :=
        (commit_.ends (fun _ => Core.Step.result_stuck (.values [.i32 0])) quiet).mp finish
      cases he
      exact ⟨_, .values ran hp len ho, rfl⟩
    | trap => cases finish; exact ⟨_, .trap ran hp, rfl⟩
    | throw => cases finish; exact ⟨_, .thrown ran hp, rfl⟩
  · rintro ⟨r, effect, hc⟩
    have run := steps hm rep local0 fits hx bound hi hn reg effect
    rw [← hc] at run
    exact run

theorem steps_iff :
    Steps P host ⟨s, f, expression (invokeWord registered i sig)⟩ ⟨t, g, r.toAdmin⟩ ↔
      Effect P host s f ma mi im a sig t g r := by
  refine ⟨fun run => ?_, steps hm rep local0 fits hx bound hi hn reg⟩
  obtain ⟨q, effect, he⟩ := (reaches_iff hm rep local0 fits hx bound hi hn reg conforms
    (Entry.Invocation.pastCall_result r) (fun _ => Core.Step.result_stuck r)).mp run
  have eq : r = q := by
    simpa only [SingleThreaded.Exec.BehaviourRefinement.codeOutcome?_toAdmin, Option.some.injEq]
      using congrArg SingleThreaded.Exec.codeOutcome? he
  cases eq
  exact effect

theorem exits :
    ResultExits P host 1 ⟨s, f, expression (invokeWord registered i sig)⟩ := by
  intro c out run exit_
  obtain ⟨r, _, hc⟩ := (reaches_iff hm rep local0 fits hx bound hi hn reg conforms
    (Entry.Invocation.pastCall_exit exit_) (Abstract.labelExit_stuck exit_)).mp run
  exact ⟨r, hc⟩

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Proofs
