module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Defs

/-! # Open semantics for a resident builtin in the current Core store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin

open Core Numerics
variable {H : Type}

/-- Direct imports are always available. In registered mode availability
is the state of table zero. Both index spaces start at zero. -/
structure Linked (s : Store H) (m : ModuleInst) (ws : Words.Table)
    (registered ready : Bool) : Prop where
  size : ws.length < 2 ^ 32
  installed : Words.Installed s m ws
  direct : registered = false → ready = true
  table : registered = true → Register.Rep s m ws.length ready
  types : registered = true → ∀ (i : Nat) (d : Words.Descriptor), ws[i]? = some d → m.types[i]? = some d.sig.defined

def lookup (ws : Words.Table) (ready : Bool) (id : Cell) : Option Words.Descriptor :=
  if ready then ws[id.toNat]? else none

def arity (ws : Words.Table) (ready : Bool) (id : Cell) : Option (Nat × Nat) :=
  (lookup ws ready id).map fun d => (d.sig.inputs, d.sig.outputs)

/-- The checks operate on natural counts. Only the growth request uses
a zero-based slot index. -/
def need (depth : Nat) (sig : Words.Signature) : Option Cell :=
  if sig.inputs < sig.outputs then
    some (BitVec.ofNat 32 (depth - sig.inputs + sig.outputs - 1))
  else none

inductive Decision where
  | stop (status : Status)
  | call (d : Words.Descriptor) (mem : MemInst)

/-- The order of the checks is observable, including for an uninitialized
table. Failed checks do not invoke the provider or change the store. -/
inductive Preflight (P : Profile) (ma : Nat) (mi : MemInst) (limit depth : Nat) :
    Option Words.Descriptor → Decision → Prop where
  | missing : Preflight P ma mi limit depth none (.stop .unavailable)
  | short {d} (h : depth < d.sig.inputs) :
      Preflight P ma mi limit depth (some d) (.stop .underflow)
  | full {d} (h : d.sig.inputs ≤ depth) (h' : limit < depth - d.sig.inputs + d.sig.outputs) :
      Preflight P ma mi limit depth (some d) (.stop .dataLimit)
  | refused {d} (h : d.sig.inputs ≤ depth) (h' : depth - d.sig.inputs + d.sig.outputs ≤ limit)
      (r : Step.Reserve P ma mi (need depth d.sig) none) :
      Preflight P ma mi limit depth (some d) (.stop .allocation)
  | granted {d next} (h : d.sig.inputs ≤ depth) (h' : depth - d.sig.inputs + d.sig.outputs ≤ limit)
      (r : Step.Reserve P ma mi (need depth d.sig) (some next)) :
      Preflight P ma mi limit depth (some d) (.call d next)

def selector (im : Image) : Cell := im (.slot .imm (im (.hdr .pc)))

def check (P : Profile) (ma : Nat) (mi : MemInst) (im : Image) (b : Bounds)
    (ws : Words.Table) (ready : Bool) : Decision → Prop :=
  Preflight P ma mi b.data.toNat (im (.hdr .sp)).toNat (lookup ws ready (selector im))

/-- The imported function sees the store *after* reservation. All provider
effects, including those before a trap or throw, pass to the next command. -/
inductive Effect (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (ma : Nat) (mi : MemInst) (im : Image) (b : Bounds) (ws : Words.Table) (ready : Bool) :
    Store H → Frame → Result → Prop where
  | stop {e} (h : check P ma mi im b ws ready (.stop e)) :
      Effect P host s f ma mi im b ws ready s f (.values [.i32 e.code])
  | call {d next a t g r} (h : check P ma mi im b ws ready (.call d next))
      (addr : f.module.funcs[(selector im).toNat]? = some a)
      (invoke : Invoke.Effect P host (s.setMem ma next) f ma next im a d.sig t g r) :
      Effect P host s f ma mi im b ws ready t g r

/-- Required only of actual invocations reached after a successful preflight. -/
def Conforms (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (ma : Nat) (mi : MemInst) (im : Image) (b : Bounds) (ws : Words.Table) (ready : Bool) : Prop :=
  ∀ d next a, check P ma mi im b ws ready (.call d next) →
    f.module.funcs[(selector im).toNat]? = some a →
    Invoke.Conforms P host (s.setMem ma next) f im a d.sig

end Silmaril.Wasm.Execution.ForthEngine.Builtin
