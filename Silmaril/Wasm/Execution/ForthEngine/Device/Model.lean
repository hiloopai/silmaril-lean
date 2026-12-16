module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Instance.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Device.Memory.Defs

/-! # Representation and the exact concrete store update -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

open Core

variable {H : Type}

/-- Relate the independent cell model to the installed functions and their
current private memory. Other modules can share the Core store. -/
structure Live (n base addr : Nat) (s : Store H) (d : State) : Prop where
  installed : Installed n s base addr
  memory : ∃ mi, s.mems[addr]? = some mi ∧ Memory.Rep n mi d

def result : Reply → Result
  | none => .trap
  | some xs => .values (xs.map Val.i32)

/-- Exact byte update for a successful store. Missing memory or bytes are
unreachable for an accepted index under `Live`. -/
def post (n addr : Nat) (s : Store H) : Call → Store H
  | .fetch _ => s
  | .store v i =>
    if i.toNat < n then
      match s.mems[addr]? with
      | none => s
      | some mi =>
        match Execution.Memory.store mi.bytes (i.toNat * 4) (count := 4) v with
        | none => s
        | some bs => s.setMem addr { mi with bytes := bs }
    else s

def Call.source (q : Call) (s : Store H) (base : Nat) : Config H :=
  invoke s (base + q.word.index) (q.args.map Val.i32)

end Silmaril.Wasm.Execution.ForthEngine.Device
