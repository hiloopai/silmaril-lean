module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Client
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Engine.Client

/-! # Exact entry, registration and rejection at the resident ABI -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine

open Core Numerics SingleThreaded.Det
variable {S H : Type} {mi : ModuleInst} {P : Profile} {host : HostSemantics H}
  {n base : Nat} {reg : Bool} {bodies : Module.Bodies} {s t : Store H} {r : Reply}
  {f : Transition S Cmd Reply} {repr : S → Store H → Prop}

theorem init_iff (bind : Initializer mi n base reg s)
    (table : reg = true → ∃ ready, Register.Rep s mi n ready) :
    named P host mi s .initialize t r ↔
      command (invoked P host base) (installer mi n reg) s .initialize t r :=
  Proofs.init_iff bind table

theorem Interface.after {q : Request} (hh : host = noHost ∨ HostOk host)
    (hs : Interface mi n base bodies reg s) (h : Call P host mi s q t r) :
    Interface mi n base bodies reg t :=
  Proofs.interface_after hh hs h

/-- The command grammar and the mode characterize admission exactly.
A blocked or diverging call must not be mistaken for a rejection. -/
theorem Interface.admits_iff (hs : Interface mi n base bodies reg s) (q : Request) :
    (∃ a, Admitted mi s q a) ↔ ∃ c : Cmd, q = c.encode ∧ (c = .initialize → reg = true) :=
  Proofs.admits_iff hs q

/-- Positive repetitions all return zero, changing the private table only once. -/
theorem repeated_init_iff (bind : Initializer mi n base true s) {ready : Bool}
    (table : Register.Rep s mi n ready) (k : Nat) {rs : List Reply} :
    Session.Run (Call P host mi) s (List.replicate (k + 1) Cmd.initialize.encode) t rs ↔
      t = Register.installed s mi n ∧ rs = List.replicate (k + 1) (.done (ForthEngine.Run.status 0)) :=
  Proofs.repeated_init_iff bind table k

theorem Interface.malformed_iff (hs : Interface mi n base bodies reg s) {q : Request}
    (bad : ¬ ∃ c : Cmd, q = c.encode) :
    Call P host mi s q t r ↔ t = s ∧ r = .rejected :=
  Proofs.malformed_iff hs bad

/-- Arbitrary client requests, including wrong names, arities and types. -/
theorem client_exact (names : Names mi)
    (bind : ∀ {x s}, repr x s → Module.Installed s mi n base bodies ∧ Initializer mi n base reg s)
    (h : Exact f (named P host mi) repr) :
    Exact (client f) (Call P host mi) repr :=
  Proofs.client_exact names bind h

/-- Installation establishes the optional initializer's exact behavior.
The abstract registration update must preserve the state relation. -/
theorem engine_exact {basic : Transition S Step.Basic Result} {enable : S → S}
    (hh : host = noHost ∨ HostOk host) (code : Loops n bodies)
    (abi : ∀ {x s}, repr x s → Interface mi n base bodies reg s)
    (table : ∀ {x s}, repr x s → reg = true → ∃ ready, Register.Rep s mi n ready)
    (post : ∀ {x s}, repr x s → reg = true → repr (enable x) (Register.installed s mi n))
    (atom : Exact basic (invoked P host base) repr) :
    Exact (command basic (if reg then some enable else none)) (named P host mi) repr :=
  Proofs.engine_exact hh code abi table post atom

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine
