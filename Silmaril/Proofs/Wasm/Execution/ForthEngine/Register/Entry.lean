module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Session.Thms
import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Wasm.Execution.Core.Typing.Store
import Silmaril.Wasm.Execution.Core.Sim.ExitLift

/-! # Lifting the registration body through Core entry -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs

open Core Validation

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {s t : Store H} {mi : ModuleInst} {a n : Nat} {b : Bool} {ty : TypeIdx} {dt : DefType}
  {dest : Config H} {r : Result} {reply : Session.Reply}

private theorem exits (h : Rep s mi n b) {f : Frame} (hf : f.module = mi) :
    ResultExits P host 1 ⟨s, f, expression (Register.initialize n ty).body⟩ := by
  rintro ⟨u, g, code⟩ _ run lab
  have eq := (initialize_iff h hf (Abstract.labelExit_stuck lab)).mp run
  exact ⟨.values [.i32 0], congrArg Config.code eq⟩

private theorem result_zero (eq : r.toAdmin = [constI32 0]) : r = .values [.i32 0] := by
  cases r with
  | trap | throw _ => cases eq
  | values vs => exact congrArg Result.values (Sim.vals_injective eq)

theorem initialize_invoke_iff (h : Rep s mi n b)
    (hf : s.funcs[a]? = some ⟨dt, mi, .wasm (Register.initialize n ty)⟩)
    (he : Expand dt (Ty.funcOf [] [.i32])) :
    Entry.Finishes P host (invoke s a []) dest r ↔
      dest = ⟨installed s mi n, {}, [constI32 0]⟩ ∧ r = .values [.i32 0] := by
  rw [Entry.Invocation.invoke_result_iff hf rfl he rfl (exits h rfl)]
  constructor
  · rcases dest with ⟨u, g, code⟩
    rintro ⟨rfl, rfl, _, _, body⟩
    have eq := (initialize_iff h rfl (fun _ => Step.result_stuck r)).mp body
    obtain ⟨rfl, _, zero⟩ := Config.mk.inj eq
    exact ⟨by rw [zero], result_zero zero⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_, _, (Register.initialize_forced h rfl ty).steps⟩
    intro vs eq
    cases eq
    rfl

theorem initialize_call_iff (h : Rep s mi n b)
    (hf : s.funcs[a]? = some ⟨dt, mi, .wasm (Register.initialize n ty)⟩)
    (he : Expand dt (Ty.funcOf [] [.i32])) (name : Game.Accept.exportFunc? mi "initialize" = some a) :
    Session.Call P host mi s ⟨"initialize", []⟩ t reply ↔
      t = installed s mi n ∧ reply = .done (.values [.i32 0]) := by
  have ok : Session.Admitted mi s ⟨"initialize", []⟩ a := ⟨name, _, _, _, hf, he, .nil⟩
  rw [Session.Call.admitted_iff ok]
  constructor
  · rintro ⟨_, _, run, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := (initialize_invoke_iff h hf he).mp run
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, (initialize_invoke_iff h hf he).mpr ⟨rfl, rfl⟩, rfl, rfl⟩

theorem initialize_rejected_iff {args : List Val}
    (hf : s.funcs[a]? = some ⟨dt, mi, .wasm (Register.initialize n ty)⟩)
    (he : Expand dt (Ty.funcOf [] [.i32])) (name : Game.Accept.exportFunc? mi "initialize" = some a)
    (bad : args ≠ []) :
    Session.Call P host mi s ⟨"initialize", args⟩ t reply ↔ t = s ∧ reply = .rejected := by
  have denied : ¬ ∃ addr, Session.Admitted mi s ⟨"initialize", args⟩ addr := by
    rintro ⟨addr, export_, fi, ps, rs, found, ty_, valsOk⟩
    obtain rfl := Option.some.inj (name.symm.trans export_)
    obtain rfl := Option.some.inj (hf.symm.trans found)
    have eq := Expand.func_eq he ty_
    cases eq
    exact bad (List.eq_nil_of_length_eq_zero valsOk.length_eq)
  constructor
  · intro call
    cases call with
    | reject _ => exact ⟨rfl, rfl⟩
    | invoke ok _ => exact (denied ⟨_, ok⟩).elim
  · rintro ⟨rfl, rfl⟩
    exact .reject denied

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
