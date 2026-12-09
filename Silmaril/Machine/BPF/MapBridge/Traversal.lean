module

public import Silmaril.Machine.BPF.MapBridge.Effects
public import Silmaril.Machine.BPF.Loops.Defs

/-! A stable, read-only snapshot for helper 164. Hash order is one
model choice. Array enumeration includes all the implicit zero slots. -/

@[expose] public section
namespace Silmaril.Machine.BPF.MapBridge

open Maps
abbrev Entry := Bytes × Bytes

def lane (m : State) (cpu : Nat) : Nat := if m.spec.perCpu then cpu else 0

def keys (m : State) : List Bytes :=
  if m.spec.isArray then (List.range m.capacity).map (little 4)
  else m.table.map Prod.fst

def entry (m : State) (cpu : Nat) (k : Bytes) : Option Entry :=
  ((ValueRef.mk k (lane m cpu)).read m).map (k, ·)

def snapshot (m : State) (cpu : Nat) : Option (List Entry) := do
  guard ((m.spec.isArray || m.spec.isHash) && cpu < m.cpus)
  (keys m).mapM (entry m cpu)

abbrev Callback (σ : Type) := State → Bytes → Bytes → σ → Loops.Control × σ

def forEachMap {σ : Type} (m : State) (cpu : Nat) (flags : UInt64) (f : Callback σ)
    (s : σ) : Option (Loops.Reply σ) := do
  let xs ← snapshot m cpu
  return Loops.bpfForEachMapElem m xs flags f s

/-- R2 names a supplied total callback, R3 is its context and R4 the
flags. The callback threads VM memory and has no map mutation interface. -/
abbrev Callbacks := Extended.Word → Option (Extended.Word → Callback Extended.Memory)

def traversal (callbacks : Callbacks) (cpu : Nat) (r : Request) :
    Option (Loops.Reply Extended.Memory) := do
  guard (r.args 0 == some handle)
  let f ← callbacks (← r.args 1)
  let ctx ← r.args 2
  let flags ← r.args 3
  forEachMap r.world.shared cpu (UInt64.ofBitVec flags) (f ctx) r.world.memory

def withCallbacks (callbacks : Callbacks) (cpu : Nat) : Driver := fun _ r =>
  if r.target == .inl 164 then
    match traversal callbacks cpu r with
    | none => .fail (.rejected .external)
    | some result =>
      let w := { r.world with memory := result.state }
      .returned (.ofInt 64 result.rc) (expose w w.shared [])
  else oracle cpu r

end Silmaril.Machine.BPF.MapBridge
