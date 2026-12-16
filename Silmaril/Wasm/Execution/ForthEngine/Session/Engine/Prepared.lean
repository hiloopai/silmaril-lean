module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Client
public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link

/-! # Startup facts for sessions on emitted engines -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine

open Core

/-- The original provider store determines the addresses of the new
functions and memory. Registered slots start null. -/
structure Prepared {H : Type} (b : Bounds) (ws : Words.Table) (reg : Bool) (pages : Option Nat)
    (s : Store H) (as : List Nat) (ready : Entry.Ready H) : Prop where
  bounds : b.valid
  width : ws.length + 10 ≤ 2 ^ 32
  limit : pages.getD 65536 ≤ 65536
  allocated : Module.Allocated s ready.store ready.instance_ as ws (Module.bodies b ws reg)
    (Module.extra ws.length reg pages)
  abi : Interface ready.instance_ ws.length s.funcs.length (Module.bodies b ws reg) reg ready.store
  words : Words.Installed ready.store ready.instance_ ws
  fresh : reg = true → Register.Rep ready.store ready.instance_ ws.length false
  memory : ready.store.mems[s.mems.length]? = some (Module.initialMemory pages)
  zero : Memory.Rep (Module.initialMemory pages) Image.zero

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine
