module

public import Silmaril.Machine.Ghidra.Varint.Codec.Fixture

/-! The lift is serialized as typed Lean syntax. This checks the parts
that the constructors alone cannot enforce, including unreachable packets. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Codec

namespace Decode

/-- Track unique-space writes in order within one IMARK. Aligned cells
of at most eight bytes cannot partially overlap. -/
abbrev Temps := List (Nat × Nat)

def input (temps : Temps) : Varnode → Except Fault Unit
  | .k n x =>
    if n ∈ [1, 4, 8] && x < modulus n then .ok () else .error .badWidth
  | .u i n => do
    let some (_, size) := temps.find? (·.1 == i) | throw .undefinedTemp
    unless size == n do throw .badWidth
  | .RIP => .error .unsupported
  | _ => .ok ()

def output (temps : Temps) : Varnode → Except Fault Temps
  | .u i n => do
    unless i % 8 == 0 && n ∈ [1, 4, 8] do throw .badWidth
    if let some (_, size) := temps.find? (·.1 == i) then
      unless size == n do throw .badWidth
    return (i, n) :: temps
  | .k .. => .error .badOperand
  | .AL | .CL | .DL | .SIL | .R8B | .RSP | .RIP => .error .unsupported
  | _ => .ok temps

/-- Gaps are inter-function alignment bytes. Only the public tail jump
may take control from one function to another. -/
def owner (pc : Nat) : Option Entry :=
  if pc < 191 then some .helper
  else if 192 ≤ pc && pc < 257 then some .put
  else if 272 ≤ pc && pc < 784 then some .get
  else none

def jump (markers : List Nat) (pc dst : Nat) (direct : Bool) : Except Fault Unit := do
  unless markers.contains dst && (owner dst).isSome do throw .badPC
  unless owner pc == owner dst || (direct && pc == 207 && dst == 0) do throw .badPC

def fallthrough (pc next : Nat) : Except Fault Unit := do
  unless (owner pc).isNone || owner pc == owner next do throw .badPC

/-- Only a final operation can branch. All other operations must have
valid operands and sizes on the path through this packet. -/
def ops (markers : List Nat) (pc next : Nat) : List Op → Temps → Except Fault Unit
  | [], _ => fallthrough pc next
  | .unary op dst a :: rest, t => do
    unless op.widths dst.size a.size do throw .badWidth
    input t a
    ops markers pc next rest (← output t dst)
  | .binary op dst a b :: rest, t => do
    unless op.widths dst.size a.size b.size do throw .badWidth
    input t a
    input t b
    ops markers pc next rest (← output t dst)
  | .LOAD_RAM dst addr :: rest, t => do
    unless dst.size == 1 && addr.size == 8 do throw .badWidth
    input t addr
    ops markers pc next rest (← output t dst)
  | .STORE_RAM addr src :: rest, t => do
    unless addr.size == 8 && (src.size == 1 || src.size == 8) do throw .badWidth
    input t addr
    input t src
    ops markers pc next rest t
  | [.CBRANCH target cond], t => do
    unless cond.size == 1 do throw .badWidth
    input t cond
    jump markers pc target false
    fallthrough pc next
  | [.BRANCH target], _ => jump markers pc target true
  | _, _ => .error .unsupported

def packet (markers : List Nat) (i : Instr) : Except Fault Unit := do
  match i.ops with
  | [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] =>
    unless i.size == 1 do throw .unsupported
  | .LOAD_RAM .RIP _ :: _ => throw .unsupported
  | _ => ops markers i.pc (i.pc + i.size) i.ops []

/-- Positive contiguous spans make each fallthrough a marker or the end
of the image. No packet may straddle a symbol boundary. -/
def image (markers : List Nat) : List Instr → Nat → Except Fault Unit
  | [], endPC => if endPC == 784 then .ok () else .error .badPC
  | i :: rest, pc => do
    unless i.pc == pc && 0 < i.size && i.size ≤ 15 &&
        owner pc == owner (pc + i.size - 1) do throw .badPC
    packet markers i
    image markers rest (pc + i.size)

end Decode

/-- Structural checks alone allow well-typed instructions with changed meanings. -/
def validate (raw : List Instr) : Except Fault Unit :=
  Decode.image (raw.map Instr.pc) raw 0

/-- Admit only the complete SQLite lift, including linkage, padding and
flag operations. The interpreter consumes these same raw packets. -/
def decode (raw : List Instr) : Except Fault (List Instr) :=
  match validate raw with
  | .error e => .error e
  | .ok () => if raw = code then .ok raw else .error .profileMismatch

end Silmaril.Machine.Ghidra.Varint.Codec
