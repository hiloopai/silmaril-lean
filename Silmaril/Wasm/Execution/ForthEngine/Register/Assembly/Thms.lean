module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Prepare.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Entry.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Module.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Assembly

/-! # Registration in an assembled Forth engine -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register

open Core

variable {H : Type} {s t : Store H} {mi : ModuleInst} {as : List Nat} {ws : Words.Table}
  {b : Module.Bodies} {x : Module.Extra}

/-- The registration table and declarative segment give the module
shape required by the Core preparation theorems. -/
theorem assembled_shape (tabs : x.tables = [table ws.length]) (elems : x.elems = [declarations ws.length]) :
    Shape (Module.assemble ws b x) ws.length :=
  Proofs.assembled_shape tabs elems

theorem no_initializer (al : Module.Allocated s t mi as ws b x) (ex : x.exports = []) :
    Game.Accept.exportFunc? mi "initialize" = none :=
  Proofs.no_initializer al ex

/-- The optional initializer follows the ten standard ABI functions.
The store address starts from the incoming store's function count. -/
theorem initializer_bound (al : Module.Allocated s t mi as ws b x)
    (ha : as.length = ws.length) (fits : ws.length + 10 < 2 ^ 32)
    (fn : x.funcs = [Register.initialize ws.length (Module.Export.reset.typeIdx ws.length)])
    (ex : x.exports = [⟨"initialize", .func (Words.idx (ws.length + 10))⟩]) :
    Game.Accept.exportFunc? mi "initialize" = some (s.funcs.length + 10) ∧
      t.funcs[s.funcs.length + 10]? = some ⟨Module.Export.reset.defined, mi,
        .wasm (Register.initialize ws.length (Module.Export.reset.typeIdx ws.length))⟩ :=
  Proofs.initializer_bound al ha fits fn ex

/-- The first named registration after actual Core preparation. No premise
about the contents of the store, the table or the initializer binding is needed. -/
theorem ready_initialize_iff {P : Numerics.Profile} {host : HostSemantics H}
    {v : Entry.Ready H} {reply : Session.Reply} (fits : ws.length + 10 < 2 ^ 32)
    (fn : x.funcs = [Register.initialize ws.length (Module.Export.reset.typeIdx ws.length)])
    (ex : x.exports = [⟨"initialize", .func (Words.idx (ws.length + 10))⟩])
    (tabs : x.tables = [table ws.length]) (elems : x.elems = [declarations ws.length])
    (load : Entry.ReadyAfter P host ⟨s, Module.assemble ws b x, as.map .func⟩ v) :
    Session.Call P host v.instance_ v.store ⟨"initialize", []⟩ t reply ↔
      t = installed v.store v.instance_ ws.length ∧ reply = .done (.values [.i32 0]) :=
  Proofs.ready_initialize_iff fits fn ex tabs elems load

end Silmaril.Wasm.Execution.ForthEngine.Register
