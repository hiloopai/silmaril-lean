module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Session.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Entry

/-! # Calling the exported registration function -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register

open Core Validation

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {s t : Store H} {mi : ModuleInst} {a n : Nat} {b : Bool} {ty : TypeIdx} {dt : DefType}
  {dest : Config H} {r : Result} {reply : Session.Reply}

/-- Entry restores the caller's empty frame and returns zero. The post-store
is the current store with the private table installed. -/
theorem initialize_invoke_iff (h : Rep s mi n b)
    (hf : s.funcs[a]? = some ⟨dt, mi, .wasm (Register.initialize n ty)⟩)
    (he : Expand dt (Ty.funcOf [] [.i32])) :
    Entry.Finishes P host (invoke s a []) dest r ↔
      dest = ⟨installed s mi n, {}, [constI32 0]⟩ ∧ r = .values [.i32 0] :=
  Proofs.initialize_invoke_iff h hf he

/-- Applies before or after registration. On a registered table,
`Rep.reinstall` identifies the post-store with the input store. -/
theorem initialize_call_iff (h : Rep s mi n b)
    (hf : s.funcs[a]? = some ⟨dt, mi, .wasm (Register.initialize n ty)⟩)
    (he : Expand dt (Ty.funcOf [] [.i32])) (name : Game.Accept.exportFunc? mi "initialize" = some a) :
    Session.Call P host mi s ⟨"initialize", []⟩ t reply ↔
      t = installed s mi n ∧ reply = .done (.values [.i32 0]) :=
  Proofs.initialize_call_iff h hf he name

/-- Rejection precedes execution and needs no table invariant. -/
theorem initialize_rejected_iff {args : List Val}
    (hf : s.funcs[a]? = some ⟨dt, mi, .wasm (Register.initialize n ty)⟩)
    (he : Expand dt (Ty.funcOf [] [.i32])) (name : Game.Accept.exportFunc? mi "initialize" = some a)
    (bad : args ≠ []) :
    Session.Call P host mi s ⟨"initialize", args⟩ t reply ↔ t = s ∧ reply = .rejected :=
  Proofs.initialize_rejected_iff hf he name bad

end Silmaril.Wasm.Execution.ForthEngine.Register
