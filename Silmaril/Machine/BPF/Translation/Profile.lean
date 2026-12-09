module

public import Silmaril.Machine.BPF.Classic.Defs
public import Silmaril.Machine.BPF.Extended.Defs
public import Silmaril.Machine.BPF.Translation.Compiler

@[expose] public section
namespace Silmaril.Machine.BPF.Translation

variable {σ : Type}

/-- Exclude ancillary selectors and header-relative constant loads. -/
def supported : ISA.Classic.Insn → Bool
  | .loadAbs _ k => k.toInt ≥ 0 && (Classic.ancillary? k).isNone
  | .loadMsh k => k.toInt ≥ 0
  | _ => true

/-- No header-relative packet data is visible. Even wrapped indirect
offsets in the Linux network-header window resolve past the packet. -/
def Flat (e : Classic.Env) : Prop :=
  e.networkOffset ≥ e.packet.size ∧ e.macOffset = none

def flat (packet : Array ISA.Byte) : Classic.Env :=
  { packet, networkOffset := packet.size }

/-- The flat restriction is only needed when a program uses IND. -/
def PacketProfile (p : List ISA.Classic.Insn) (e : Classic.Env) : Prop :=
  ∀ size k, .loadInd size k ∈ p → Flat e

/-- Explicit calling convention for the model. R1 supplies length, the
legacy packet instructions consult the separate packet in the VM world. -/
def entry (e : Classic.Env) (w : Extended.World σ) : Extended.State σ :=
  Extended.initial { w with packet := e.packet.toList }
    ((BitVec.ofNat 32 e.packet.size).setWidth 64)

/-- Upper bound including the prologue and the final exit or drop. -/
def budget (n : Nat) : Nat := 3 + 6 * n

end Silmaril.Machine.BPF.Translation
