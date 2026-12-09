module

public import Silmaril.Machine.BPF.Programs.Environment

/-! Small deterministic Linux host instances. Context arguments to helpers are implicit. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Programs

/-- Resolve only the selected helper, with no additional requirements. -/
def onlyHelper (id : Nat) (c : Callee) : Option Requirements :=
  if c = .helper id then some {} else none

namespace Xdp

def profile : Profile := { hook := .attach .xdp, resolve := onlyHelper 23 }

def initial (length ingress queue : UInt32) : State (Option UInt32) :=
  { host := none
    ctx := fun
      | 0 | 8 => some (.ref 0)
      | 4 => some (.ref length.toNat)
      | 12 => some (.scalar ingress.toUInt64)
      | 16 => some (.scalar queue.toUInt64)
      | _ => none }

/-- Helper 23 sets the pending redirect index on success. Delivery is a later effect. -/
def handle : Handler (Option UInt32)
  | .helper 23, [.scalar index, .scalar flags], s =>
      if flags = 0 then some (.scalar 4, { s with host := some index.toUInt32 })
      else some (.scalar 0, s)
  | _, _, _ => none

end Xdp

namespace SocketFilter

def profile : Profile := { hook := .socketFilter, resolve := onlyHelper 47 }

/-- Full socket with an already translated UID and initially zero control words. -/
def initial (length uid : UInt32) : State UInt32 :=
  { host := uid
    ctx := fun o => if o = 0 then some (.scalar length.toUInt64)
      else if 48 ≤ o ∧ o < 68 ∧ o % 4 = 0 then some (.scalar 0) else none }

def handle : Handler UInt32
  | .helper 47, [], s => some (.scalar s.host.toUInt64, s)
  | _, _, _ => none

end SocketFilter

namespace Fentry

/-- An enabled trampoline with one scalar 64-bit argument. -/
def profile : Profile :=
  { hook := .attach .traceFentry, schema := [.ro "arg0" 0 .u64],
    gplCompatible := true, resolve := onlyHelper 185 }

def initial (arg : UInt64) : State Unit :=
  { host := (), ctx := fun o => if o = 0 then some (.scalar arg) else none }

def handle : Handler Unit
  | .helper 185, [], s => some (.scalar 1, s)
  | _, _, _ => none

end Fentry

end Silmaril.Machine.BPF.Programs
