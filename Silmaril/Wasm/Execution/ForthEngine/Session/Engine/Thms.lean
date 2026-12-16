module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Loops
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Engine.Compose

/-! # Repeated control over a supplied semantics of basic commands -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine

open Core Numerics SingleThreaded.Det
variable {S T : Type} {f : Transition S Step.Basic Result} {g : Transition T Step.Basic Result}
  {R : S → T → Prop} {i : Option (S → S)} {j : Option (T → T)}

/-- Transfer all control commands using only the forward simulation on
basic operations and the optional registration update. -/
theorem command_forward
    (forth : ∀ {s t q s' a}, R s t → f s q s' a → ∃ t', g t q t' a ∧ R s' t')
    (init : Option.Rel (fun u v => ∀ s t, R s t → R (u s) (v t)) i j)
    {x y c x' r} (hr : R x y) (h : command f i x c x' r) :
    ∃ y', command g j y c y' r ∧ R x' y' :=
  Proofs.command_forward (f := f) (g := g) forth init hr h

theorem command_exact (basic : Exact f g R)
    (init : Option.Rel (fun u v => ∀ s t, R s t → R (u s) (v t)) i j) :
    Exact (command f i) (command g j) R :=
  Proofs.command_exact basic init

variable {H : Type} {P : Profile} {host : HostSemantics H} {mi : ModuleInst}
  {n base : Nat} {bodies : Module.Bodies} {s t : Store H} {r : Reply}
  {install : Option (Store H → Store H)} {repr : S → Store H → Prop}

theorem absent_iff {q : Request} (bad : Game.Accept.exportFunc? mi q.name = none) :
    Call P host mi s q t r ↔ t = s ∧ r = .rejected :=
  Proofs.absent_iff bad

/-- The basic operations here are Core invocations. The composed operations
use the call-counted loop specification. No hypothesis on the behavior of
the basic operations or of imported Wasm functions is required. -/
theorem direct_iff (hh : host = noHost ∨ HostOk host)
    (hs : Resident mi n base bodies s) (code : Loops n bodies)
    (absent : Game.Accept.exportFunc? mi "initialize" = none) {cs : List Cmd} {rs : List Reply} :
    Session.Run (command (invoked P host base) none) s cs t rs ↔
      Session.Run (Call P host mi) s (cs.map Cmd.encode) t rs :=
  Proofs.direct_iff hh hs code absent

/-- When basic commands have an independent semantics, supply the local
proofs for those commands and registration. The two loop exports need no
further correctness assumptions. Apply `Exact.runs` for repeated calls. -/
theorem lift_exact (hh : host = noHost ∨ HostOk host) (code : Loops n bodies)
    (resident : ∀ {x s}, repr x s → Resident mi n base bodies s)
    (basic : Exact f (invoked P host base) repr)
    (init : Option.Rel (fun u v => ∀ x s, repr x s → repr (u x) (v s)) i install)
    (entry : ∀ {x s t r}, repr x s → (named P host mi s .initialize t r ↔
      command (invoked P host base) install s .initialize t r)) :
    Exact (command f i) (named P host mi) repr :=
  Proofs.lift_exact hh code resident basic init entry

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine
