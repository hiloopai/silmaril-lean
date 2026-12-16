module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Hoare.Defs
public import Silmaril.Wasm.Logic.Hoare.Thms

/-! # Reading the postcondition at all three Core terminal forms -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs.Every
open Core Logic.Hoare Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H}
variable {s t : Store H} {f g : Frame} {r : Result} {budget : Option Nat}
variable {ready : Store H → Prop} {call : Store H → Store H → Result → Prop}

theorem reflects {code : List Admin}
    (wp : HWP P host s f code (fun t _ => runnerPost call budget s t))
    (h : Steps P host ⟨s, f, code⟩ ⟨t, g, r.toAdmin⟩) :
    ∃ k, Executes call budget k s t r := by
  cases r with
  | values vs =>
    obtain ⟨x, rfl, hr⟩ := wp.sound_vals h
    exact hr
  | trap => exact wp.sound_trap h
  | throw a => exact wp.sound_throw h

theorem invokeReflects {args : List Val} {a : Nat} {S : FSpec H}
    (valid : FSpecValid P host a S) (pre : S.pre s args)
    (post : ∀ t o, S.post s args t o → runnerPost call budget s t o)
    (h : Steps P host (invoke s a args) ⟨t, g, r.toAdmin⟩) :
    ∃ k, Executes call budget k s t r := by
  refine reflects (f := {}) (code := (invoke s a args).code) ?_ h
  refine HWP.mono ?_ (valid.hwp_invoke pre)
  rintro t _ _ ⟨_, ⟨vs, rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨e, rfl, hr⟩⟩ <;> exact post t _ hr

theorem runInvoke {a : Nat} {fi : FuncInst H} {fuel : BitVec 32}
    (valid : FSpecValid P host a (runSpec ready call a fi))
    (lookup : s.funcs[a]? = some fi) (hs : ready s)
    (h : Steps P host (invoke s a [.i32 fuel]) ⟨t, g, r.toAdmin⟩) :
    ∃ k, Executes call (some fuel.toNat) k s t r := by
  refine invokeReflects valid ⟨lookup, hs, fuel, rfl⟩ ?_ h
  rintro t o ⟨x, hx, hr⟩
  obtain rfl := i32_inj (List.cons.inj hx).1
  exact hr

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs.Every
