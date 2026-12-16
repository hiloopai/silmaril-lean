module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Machine
public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Startup
public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Engine.Bootstrap
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Engine.Correct

/-! # Repeated commands of the emitted Core engine and the list machine -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine

open Core Numerics SingleThreaded SingleThreaded.Det
variable {H W : Type} {P : Profile} {host : HostSemantics H} {e : Single.Engine}
  {view : Store H → W} {inv : Store H → Prop} {provider : Machine.Provider W Nat}
  {x : Single.State W} {s : Store H} {o : GrowOracle}

/-- Initial relation, with whatever world the provider has after allocation. -/
theorem Prepared.rep {b : Bounds} {ws : Words.Table} {reg : Bool} {pages : Option Nat}
    {as : List Nat} {ready : Entry.Ready H} (h : Prepared b ws reg pages s as ready) (ok : inv ready.store) :
    Rep (atLoad b ws reg pages s ready) view inv
      ((atLoad b ws reg pages s ready).initial (view ready.store)) ready.store :=
  Proofs.initial_rep h ok

theorem Rep.abi (h : Rep e view inv x s) :
    Interface e.instance_ e.words.length e.base e.bodies e.registered s :=
  Proofs.abi h

theorem Rep.install (registration : Registration e view inv)
    (h : Rep e view inv x s) (reg : e.registered = true) :
    Rep e view inv x.install (Register.installed s e.instance_ e.words.length) :=
  Proofs.install registration h reg

/-- Both directions preserve the full boundary relation, even after a trap
or throw. There is no progress assumption on a provider or a drive. -/
theorem machine_exact (hh : host = noHost ∨ HostOk host)
    (hb : e.bounds.valid) (contract : Single.Contract P host e view inv provider)
    (registration : Registration e view inv) :
    Exact (machine P e provider) (named P host e.instance_) (Rep e view inv) :=
  Proofs.machine_exact hh hb contract registration

/-- Includes bad request names, arities and value types. -/
theorem requests_exact (hh : host = noHost ∨ HostOk host)
    (hb : e.bounds.valid) (contract : Single.Contract P host e view inv provider)
    (registration : Registration e view inv) :
    Exact (client (machine P e provider)) (Call P host e.instance_) (Rep e view inv) :=
  Proofs.requests_exact (machine_exact hh hb contract registration)

/-- Encode the entire command list once. The same list of raw replies and
a related state for the next session are available in either direction. -/
theorem sessions_exact (hh : host = noHost ∨ HostOk host)
    (hb : e.bounds.valid) (contract : Single.Contract P host e view inv provider)
    (registration : Registration e view inv) :
    Exact (Session.Run (machine P e provider))
      (fun s cs => Session.Run (Call P host e.instance_) s (cs.map Cmd.encode)) (Rep e view inv) :=
  Proofs.encoded_runs (machine_exact hh hb contract registration)

/-- One sufficient per-call fuel for a whole finite session. This executor
fuel is independent of the budgets supplied as arguments to run. -/
theorem checked_exact
    (hb : e.bounds.valid) (contract : Single.Contract (profile o) noHost e view inv provider)
    (registration : Registration e view inv) :
    Exact (Session.Run (client (machine (profile o) e provider)))
      (fun s qs t rs => ∃ fuel, run? o fuel e.instance_ s qs = some (t, rs)) (Rep e view inv) :=
  Proofs.checked (requests_exact (.inl rfl) hb contract registration)

/-- Exactly the same replies and final provider world, starting at any
related boundary. The more general `sessions_exact` also relates the VM. -/
theorem sessions_iff (hh : host = noHost ∨ HostOk host)
    (hb : e.bounds.valid) (contract : Single.Contract P host e view inv provider)
    (registration : Registration e view inv) (h : Rep e view inv x s)
    (cs : List Cmd) (rs : List Reply) (w : W) :
    (∃ y, Session.Run (machine P e provider) x cs y rs ∧ y.world = w) ↔
      ∃ t, Session.Run (Call P host e.instance_) s (cs.map Cmd.encode) t rs ∧ view t = w :=
  (sessions_exact hh hb contract registration).observes_iff h (fun post => by rw [post.basic.world])

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine
