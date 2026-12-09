module

public import Silmaril.Machine.BPF.Host.Defs
public import Silmaril.Machine.BPF.Translation.Defs

/-! Classic filters without packet-data loads on the little-endian Linux socket host. -/

@[expose] public section
namespace Silmaril.Machine.BPF.SocketBridge

/-- LDX W R1, [R1 + 0]. Read __sk_buff.len before overwriting the context pointer. -/
def readLength : ISA.Extended.Concrete := .core (.load .w 1 1 0)

/-- Host disables legacy packet loads throughout the stream, even in dead code. -/
def compile (p : List ISA.Classic.Insn) : Option Host.Code :=
  if p.any Translation.usesPacket then none
  else (Translation.compile p).map (readLength :: ·)

/-- Strict classic decoding in the supplied order. Host always reads little-endian slots. -/
def compileBytes (src : ISA.Endian) (bs : List ISA.Byte) : Option (List ISA.Byte) := do
  let p ← ISA.Classic.fromBytes src bs
  let q ← compile p
  return ISA.Extended.toBytes Host.config.host q

def budget (n : Nat) : Nat := Translation.budget n + 1

/-- The classic LEN operation and __sk_buff.len both observe a 32-bit word. -/
def lengthWord (e : Classic.Env) : UInt32 := UInt32.ofNat e.packet.size

def verdict (v : ISA.Imm) : Programs.Verdict :=
  if v.toNat = 0 then .drop else .capture v.toNat

/-- Agreement includes the actual wire run, the unchanged host and its complete transcript. -/
def Agrees (p : List ISA.Classic.Insn) (out : List ISA.Byte) (e : Classic.Env)
    (host : Programs.State UInt32) (fuel : Nat) : Prop :=
  ∃ h r, Classic.eval p.toArray e = .halt h ∧
    Host.runBytes Host.socketFilter out fuel host = .ok r ∧
    r.word = h.value.setWidth 64 ∧ r.verdict = verdict h.value ∧
    r.host = host ∧ r.events = [.read 0 4 (.scalar (lengthWord e).toUInt64)]

end Silmaril.Machine.BPF.SocketBridge
