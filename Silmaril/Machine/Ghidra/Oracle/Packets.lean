module

public import Silmaril.Machine.Ghidra.Oracle.Binding
public import Silmaril.Machine.Ghidra.Varint.Thms

@[expose] public section

namespace Silmaril.Machine.Ghidra.Oracle

open Varint (Instr Op)

-- Frozen proposal for this byte image, independent of the regenerated
-- Varint.code. Compare the complete expressions, including dead flag writes.
namespace Packets

def ops0 : List Op := [
  .binary .INT_AND (.u 0x6e800 4) (.k 4 7) (.k 4 63),
  .unary .COPY (.u 0x6e880 8) .RDI,
  .binary .INT_RIGHT .RDI .RDI (.u 0x6e800 4),
  .binary .INT_NOTEQUAL (.u 0x2f780 1) (.u 0x6e800 4) (.k 4 0),
  .binary .INT_SUB (.u 0x2f800 4) (.u 0x6e800 4) (.k 4 1),
  .binary .INT_RIGHT (.u 0x2f880 8) (.u 0x6e880 8) (.u 0x2f800 4),
  .binary .INT_AND (.u 0x2f900 8) (.u 0x2f880 8) (.k 8 1),
  .binary .INT_NOTEQUAL (.u 0x2fa00 1) (.u 0x2f900 8) (.k 8 0),
  .unary .BOOL_NEGATE (.u 0x2fa80 1) (.u 0x2f780 1),
  .binary .INT_AND (.u 0x2fb00 1) (.u 0x2fa80 1) .CF,
  .binary .INT_AND (.u 0x2fb80 1) (.u 0x2f780 1) (.u 0x2fa00 1),
  .binary .INT_OR .CF (.u 0x2fb00 1) (.u 0x2fb80 1),
  .binary .INT_EQUAL (.u 0x2fd00 1) (.u 0x6e800 4) (.k 4 1),
  .binary .INT_SLESS (.u 0x2fe00 1) (.u 0x6e880 8) (.k 8 0),
  .unary .BOOL_NEGATE (.u 0x2fe80 1) (.u 0x2fd00 1),
  .binary .INT_AND (.u 0x2ff00 1) (.u 0x2fe80 1) .OF,
  .binary .INT_AND (.u 0x2ff80 1) (.u 0x2fd00 1) (.u 0x2fe00 1),
  .binary .INT_OR .OF (.u 0x2ff00 1) (.u 0x2ff80 1),
  .binary .INT_NOTEQUAL (.u 0x2c500 1) (.u 0x6e800 4) (.k 4 0),
  .binary .INT_SLESS (.u 0x2c600 1) .RDI (.k 8 0),
  .unary .BOOL_NEGATE (.u 0x2c680 1) (.u 0x2c500 1),
  .binary .INT_AND (.u 0x2c700 1) (.u 0x2c680 1) .SF,
  .binary .INT_AND (.u 0x2c780 1) (.u 0x2c500 1) (.u 0x2c600 1),
  .binary .INT_OR .SF (.u 0x2c700 1) (.u 0x2c780 1),
  .binary .INT_EQUAL (.u 0x2c900 1) .RDI (.k 8 0),
  .unary .BOOL_NEGATE (.u 0x2c980 1) (.u 0x2c500 1),
  .binary .INT_AND (.u 0x2ca00 1) (.u 0x2c980 1) .ZF,
  .binary .INT_AND (.u 0x2ca80 1) (.u 0x2c500 1) (.u 0x2c900 1),
  .binary .INT_OR .ZF (.u 0x2ca00 1) (.u 0x2ca80 1),
  .binary .INT_AND (.u 0x2cb80 8) .RDI (.k 8 255),
  .unary .POPCOUNT (.u 0x2cc00 1) (.u 0x2cb80 8),
  .binary .INT_AND (.u 0x2cc80 1) (.u 0x2cc00 1) (.k 1 1),
  .binary .INT_EQUAL (.u 0x2cd80 1) (.u 0x2cc80 1) (.k 1 0),
  .unary .BOOL_NEGATE (.u 0x2ce00 1) (.u 0x2c500 1),
  .binary .INT_AND (.u 0x2ce80 1) (.u 0x2ce00 1) .PF,
  .binary .INT_AND (.u 0x2cf00 1) (.u 0x2c500 1) (.u 0x2cd80 1),
  .binary .INT_OR .PF (.u 0x2ce80 1) (.u 0x2cf00 1)
]

def ops4 : List Op := [
  .unary .COPY .RAX (.k 8 1)
]

def ops9 : List Op := [
  .CBRANCH 32 .ZF
]

def ops11 : List Op := [
  .binary .INT_MULT (.u 0x5100 8) .RAX (.k 8 1),
  .binary .INT_ADD (.u 0x5200 8) .RAX (.u 0x5100 8)
]

def ops16 : List Op := [
  .binary .INT_CARRY .CF .EAX (.k 4 1),
  .binary .INT_SCARRY .OF .EAX (.k 4 1),
  .binary .INT_ADD .EAX .EAX (.k 4 1),
  .unary .INT_ZEXT .RAX .EAX,
  .binary .INT_SLESS .SF .EAX (.k 4 0),
  .binary .INT_EQUAL .ZF .EAX (.k 4 0),
  .binary .INT_AND (.u 0x2c280 4) .EAX (.k 4 255),
  .unary .POPCOUNT (.u 0x2c300 1) (.u 0x2c280 4),
  .binary .INT_AND (.u 0x2c380 1) (.u 0x2c300 1) (.k 1 1),
  .binary .INT_EQUAL .PF (.u 0x2c380 1) (.k 1 0)
]

def ops23 : List Op := [
  .unary .BOOL_NEGATE (.u 0x12880 1) .ZF,
  .CBRANCH 16 (.u 0x12880 1)
]

def ops25 : List Op := [
  .LOAD_RAM .RIP .RSP,
  .binary .INT_ADD .RSP .RSP (.k 8 8),
  .RETURN .RIP
]

def code : List Instr := [
  ⟨0, 4, ops0⟩,
  ⟨4, 5, ops4⟩,
  ⟨9, 2, ops9⟩,
  ⟨11, 5, ops11⟩,
  ⟨16, 3, ops16⟩,
  ⟨19, 4, ops0⟩,
  ⟨23, 2, ops23⟩,
  ⟨25, 1, ops25⟩,
  ⟨26, 6, ops11⟩,
  ⟨32, 1, ops25⟩
]

end Packets

/-- Equality here is structural, including PC, size, opcode, register,
temporary, width, constant and control destination. -/
def Accepts (bytes : List UInt8) (p : List Instr) : Prop :=
  bytes = lengthBytes ∧ p = Packets.code ∧
  p.flatMap (fun i => (bytes.drop i.pc).take i.size) = lengthBytes

instance (bytes : List UInt8) (p : List Instr) : Decidable (Accepts bytes p) := by
  unfold Accepts; infer_instance

/-- Interpret the proposed packets at the parent function's observation. -/
def runCandidate {σ : Type} (p : List Instr) (x : UInt64) (caller : σ) :
    Except Varint.Fault (UInt64 × σ) := do
  let r ← Varint.execute p Varint.budget 0 { rdi := x.toNat }
  return ((r.rax % Varint.modulus 4).toUInt64, caller)

end Silmaril.Machine.Ghidra.Oracle
