module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Prepared
public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Requests
public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Ready
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Engine.Startup

/-! # From emitted bytes to a resident instance with zeroed private memory -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine

open Core Numerics SingleThreaded
variable {H : Type} {s : Store H} {as : List Nat} {dict : Words.Dictionary}
  {b : Bounds} {ws : Words.Table} {reg : Bool} {pages : Option Nat} {m : Wasm.Module}
  {P : Profile} {host : HostSemantics H} {ready : Entry.Ready H} {bs : ByteArray}

theorem loops (b : Bounds) (ws : Words.Table) (reg : Bool) :
    Loops ws.length (Module.bodies b ws reg) := ⟨rfl, rfl⟩

theorem prepared (hb : Module.build b ws reg pages = .ok m)
    (words : Words.resolveAll? s dict ws = some as)
    (h : Loaded P host ⟨s, m, as.map .func⟩ ready) : Prepared b ws reg pages s as ready :=
  Proofs.prepared hb words h

/-- Neither mode calls any provider at startup. The loader works with host
transitions disabled even if the dictionary contains partial functions. -/
theorem loaded_change {P' : Profile} {host' : HostSemantics H}
    (hb : Module.build b ws reg pages = .ok m) (h : Loaded P host ⟨s, m, as.map .func⟩ ready) :
    Loaded P' host' ⟨s, m, as.map .func⟩ ready :=
  Proofs.loaded_change hb h

/-- Exact read-back and successful preparation given checked emission and
named resolution of all imports in a well-formed incoming store. -/
theorem emitted (P : Profile) (host : HostSemantics H) (hs : StoreOk s)
    (emit : Module.emit b ws reg pages = .ok bs) (words : Words.resolveAll? s dict ws = some as) :
    Binary.Core.decode? bs = some (Module.engine b ws reg pages) ∧ ∃ ready,
      Loaded P host ⟨s, Module.engine b ws reg pages, as.map .func⟩ ready ∧
        Prepared b ws reg pages s as ready :=
  Proofs.emitted P host hs emit words

/-- Before the first registration there is already a live, private table. -/
theorem Prepared.initialize_iff (h : Prepared b ws true pages s as ready) {t : Store H} {reply : Reply} :
    Call P host ready.instance_ ready.store Cmd.initialize.encode t reply ↔
      t = Register.installed ready.store ready.instance_ ws.length ∧ reply = .done (ForthEngine.Run.status 0) :=
  init_iff h.abi.init (fun _ => ⟨false, h.fresh rfl⟩)

theorem Prepared.no_initialize (h : Prepared b ws false pages s as ready) {t : Store H} {reply : Reply} :
    Call P host ready.instance_ ready.store Cmd.initialize.encode t reply ↔
      t = ready.store ∧ reply = .rejected :=
  absent_iff h.abi.init

theorem Prepared.direct_iff (hh : host = Det.noHost ∨ HostOk host)
    (h : Prepared b ws false pages s as ready) {cs : List Cmd} {t : Store H} {rs : List Reply} :
    Session.Run (command (invoked P host s.funcs.length) none) ready.store cs t rs ↔
      Session.Run (Call P host ready.instance_) ready.store (cs.map Cmd.encode) t rs :=
  Engine.direct_iff hh h.abi.resident (loops b ws false) h.abi.init

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine
