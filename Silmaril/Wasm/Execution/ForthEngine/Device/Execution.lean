module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Model
public import Silmaril.Wasm.Execution.ForthEngine.Session.Defs

/-! # Repeated word invocation without reinstantiation -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

open Core Numerics

variable {H : Type}

def Call.request (q : Call) : Session.Request :=
  ⟨q.word.descriptor.exportName, q.args.map Val.i32⟩

def reply (r : Reply) : Session.Reply := .done (result r)

/-- One logical transition. The relation has no Core execution premises. -/
def transition (n : Nat) : Session.Transition State Call Session.Reply :=
  fun d q d' r => d' = (step n d q).1 ∧ r = reply (step n d q).2

/-- One named call, including the Core argument check and the actual post-call store. -/
def named (P : Profile) (host : HostSemantics H) (base addr : Nat) :
    Session.Transition (Store H) Call Session.Reply :=
  fun s q => Session.Call P host (modInst base addr) s q.request

/-- Compute the concrete endpoint independently of the small-step relation. -/
def posts (n addr : Nat) (s : Store H) (qs : List Call) : Store H :=
  qs.foldl (post n addr) s

end Silmaril.Wasm.Execution.ForthEngine.Device
