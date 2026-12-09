module

public import Silmaril.Machine.BPF.Extended.Defs
public import Silmaril.Machine.BPF.Maps.Defs

/-! One open map, one fixed CPU and a reserved, read-only lookup region.
The shared map state is authoritative. No kernel pointer is represented. -/

@[expose] public section
namespace Silmaril.Machine.BPF.MapBridge

abbrev World := Extended.World Maps.State
abbrev Request := Extended.Request ISA.Imm ISA.Extended.KfuncId Maps.State
abbrev Driver := Extended.Driver ISA.Imm ISA.Extended.KfuncId Maps.State

/-- Disjoint from the Extended stack and the u32-sized lookup region. -/
def handle : Extended.Word := 0x300000000
def base : Nat := 0x200000000
def address : Extended.Word := .ofNat 64 base

def config (fd : UInt32) : Extended.Config :=
  { mapFd := fun imm => if imm == fd.toBitVec then some handle else none }

/-- Read initialized cells only. Do not wrap at the end of the address space. -/
def readBytes (m : Extended.Memory) (addr : Extended.Word) (n : Nat) : Option Maps.Bytes := do
  guard (addr.toNat + n ≤ 2^64)
  (List.range n).mapM fun i => m.readByte? (addr.toNat + i)

/-- R1 is a relocated map handle, R2 a key address. Update additionally
takes a value address and flags. Explicit CPU lookup uses the low u32 of R3. -/
def decodeCall (r : Request) : Option Maps.Helper := do
  let .inl id := r.target | none
  let m := r.world.shared
  guard (m.spec.isHash || m.spec.isArray)
  guard (r.args 0 == some handle)
  let k ← readBytes r.world.memory (← r.args 1) m.spec.keySize.toNat
  match id.toNat with
  | 1 => return .lookup k
  | 2 =>
    let v ← readBytes r.world.memory (← r.args 2) m.width
    return .update k v (UInt64.ofBitVec (← r.args 3))
  | 3 => return .delete k
  | 195 => return .lookupCpu k (← r.args 2).toNat.toUInt32
  | _ => none

/-- Replace the entire previous borrow. A missing byte unmaps the cell.
Ordinary input memory, stack frames and packet data are otherwise shared. -/
def expose (w : World) (m : Maps.State) (bs : Maps.Bytes) : World :=
  { w with shared := m, memory := w.memory.replace base w.shared.width fun i =>
      match bs[i]? with
      | some b => .ro b.toBitVec
      | none => .unmapped }

def start (w : World) : Extended.State Maps.State :=
  Extended.initial (expose w w.shared [])

/-- Errors with an errno return its signed bit pattern in R0. Unsupported
operations stop the VM. A lookup miss returns NULL and revokes any borrow. -/
def respond (w : World) : Maps.Result (Maps.State × Maps.HelperReply) → Extended.Reply Maps.State
  | .error e =>
    match e.status with
    | none => .fail (.rejected .external)
    | some n => .returned (.ofInt 64 n) (expose w w.shared [])
  | .ok (m, .success) | .ok (m, .pointer none) => .returned 0 (expose w m [])
  | .ok (m, .pointer (some p)) =>
    match p.read m with
    | some bs => .returned address (expose w m bs)
    | none => .fail (.rejected .external)
  | .ok (_, .copied _) => .fail (.rejected .external)

def oracle (cpu : Nat) (r : Request) : Extended.Reply Maps.State :=
  match decodeCall r with
  | none => .fail (.rejected .external)
  | some h => respond r.world (r.world.shared.helper cpu h)

def driver (cpu : Nat) : Driver := fun _ => oracle cpu

def run (fd : UInt32) (cpu fuel : Nat) (program : List ISA.Byte) (w : World) :
    Extended.RunResult Maps.State :=
  Extended.runBytes (config fd) .linux618 .all program (driver cpu) fuel (start w)

end Silmaril.Machine.BPF.MapBridge
