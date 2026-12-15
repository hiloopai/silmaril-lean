module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Defs
public import Silmaril.Wasm.Execution.ForthFunctions.Defs

/-! # Bounded host-free sessions without reinstantiation -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session

open Core SingleThreaded
variable {H : Type}

/-- Validate the entire argument list at the current store. -/
def address? (mi : ModuleInst) (s : Store H) (q : Request) : Option Nat := do
  let sig ← ForthFunctions.resolve? mi s q.name
  if valsOk? s q.args sig.params then some sig.address else none

/-- A failed preflight returns the unchanged store. Fuel exhaustion and a
blocked host request return no reply. -/
def call? (o : GrowOracle) (fuel : Nat) (mi : ModuleInst) (s : Store H) (q : Request) :
    Option (Store H × Reply) :=
  match address? mi s q with
  | none => some (s, .rejected)
  | some a =>
    match Exec.runInvoke? o fuel s a q.args with
    | some (final, true, some r) => some (final.store, .done r)
    | _ => none

/-- Use the same per-invocation budget for each request. A trap, throw, or
rejection is recorded and processing continues. -/
def run? (o : GrowOracle) (fuel : Nat) (mi : ModuleInst) (s : Store H) :
    List Request → Option (Store H × List Reply)
  | [] => some (s, [])
  | q :: qs => do
    let (t, r) ← call? o fuel mi s q
    let (u, rs) ← run? o fuel mi t qs
    return (u, r :: rs)

/-- Instantiate once and collect just the replies. Use `run?` directly if
the client needs to continue with the final store. -/
def trace? (o : GrowOracle) (startFuel fuel : Nat) (input : Entry.ModuleInput H)
    (qs : List Request) : Option (List Reply) := do
  let ready ← ForthFunctions.start? o startFuel input
  let (_, replies) ← run? o fuel ready.instance_ ready.store qs
  return replies

end Silmaril.Wasm.Execution.ForthEngine.Session
