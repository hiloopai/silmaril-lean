module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Defs

/-! # All requests to a direct or registered resident interpreter -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine

open Core
variable {H S : Type}

/-- Extend a command semantics to arbitrary export names and Wasm values.
Requests outside the command grammar are refused without changing state.
A well-shaped request with no finite result still has no reply. -/
def client (step : Transition S Cmd Reply) : Transition S Request Reply := fun s q t r =>
  (∃ c, q = c.encode ∧ step s c t r) ∨
    ((¬ ∃ c : Cmd, q = c.encode) ∧ t = s ∧ r = .rejected)

/-- No additional function exports outside the resident ABI. -/
def Names (mi : ModuleInst) : Prop :=
  ∀ name a, Game.Accept.exportFunc? mi name = some a →
    name = "initialize" ∨ ∃ e : Module.Export, name = e.name

/-- The initializer is either absent or exactly the emitted function at the
next fresh address. This binding is independent of the current table contents. -/
def Initializer (mi : ModuleInst) (n base : Nat) (reg : Bool) (s : Store H) : Prop :=
  if reg then Game.Accept.exportFunc? mi "initialize" = some (base + 10) ∧
    s.funcs[base + 10]? = some ⟨Module.Export.reset.defined, mi,
      .wasm (Register.initialize n (Module.Export.reset.typeIdx n))⟩
  else Game.Accept.exportFunc? mi "initialize" = none

def installer (mi : ModuleInst) (n : Nat) (reg : Bool) : Option (Store H → Store H) :=
  if reg then some (fun s => Register.installed s mi n) else none

/-- The closed ABI. Table contents and memory contents are deliberately
separate from these typing and binding facts. -/
structure Interface (mi : ModuleInst) (n base : Nat) (bodies : Module.Bodies) (reg : Bool)
    (s : Store H) : Prop where
  resident : Resident mi n base bodies s
  names : Names mi
  init : Initializer mi n base reg s

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine
