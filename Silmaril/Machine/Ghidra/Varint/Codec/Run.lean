module

public import Silmaril.Machine.Ghidra.Varint.Codec.PCode

/-! Execute the raw operations of the codec. Each instruction gets fresh
unique-space cells. Data memory and the event prefix survive every branch. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Codec

structure Regs where
  rdi : Nat
  rsi : Nat
  rsp : Nat
  rax : Nat := 0
  rcx : Nat := 0
  rdx : Nat := 0
  r8 : Nat := 0
  r9 : Nat := 0
  cf : Nat := 0
  of_ : Nat := 0
  sf : Nat := 0
  zf : Nat := 0
  pf : Nat := 0
  deriving DecidableEq, Repr

structure Scratch where
  regs : Regs
  temps : List (Nat × Nat × Nat) := []

def Scratch.read (s : Scratch) : Varnode → Except Fault Nat
  | .RAX => .ok s.regs.rax
  | .EAX => .ok (s.regs.rax % modulus 4)
  | .AL => .ok (s.regs.rax % 256)
  | .RCX => .ok s.regs.rcx
  | .ECX => .ok (s.regs.rcx % modulus 4)
  | .CL => .ok (s.regs.rcx % 256)
  | .RDX => .ok s.regs.rdx
  | .EDX => .ok (s.regs.rdx % modulus 4)
  | .DL => .ok (s.regs.rdx % 256)
  | .RDI => .ok s.regs.rdi
  | .RSI => .ok s.regs.rsi
  | .ESI => .ok (s.regs.rsi % modulus 4)
  | .SIL => .ok (s.regs.rsi % 256)
  | .R8 => .ok s.regs.r8
  | .R8D => .ok (s.regs.r8 % modulus 4)
  | .R8B => .ok (s.regs.r8 % 256)
  | .R9 => .ok s.regs.r9
  | .R9D => .ok (s.regs.r9 % modulus 4)
  | .RSP => .ok s.regs.rsp
  | .RIP => .error .unsupported
  | .CF => .ok s.regs.cf
  | .OF => .ok s.regs.of_
  | .SF => .ok s.regs.sf
  | .ZF => .ok s.regs.zf
  | .PF => .ok s.regs.pf
  | .k n x =>
    if n ∈ [1, 4, 8] && x < modulus n then .ok x else .error .badWidth
  | .u i n => do
    let some (_, size, x) := s.temps.find? (·.1 == i) | throw .undefinedTemp
    unless size == n do throw .badWidth
    return x

/-- A raw four-byte write preserves the high half. When appropriate the
next operation explicitly zero-extends the new low half to eight bytes. -/
def replaceLow32 (old x : Nat) : Nat := old / modulus 4 * modulus 4 + x

def Scratch.write (s : Scratch) (dst : Varnode) (x : Nat) : Except Fault Scratch :=
  match dst with
  | .RAX => .ok { s with regs.rax := x }
  | .EAX => .ok { s with regs.rax := replaceLow32 s.regs.rax x }
  | .RCX => .ok { s with regs.rcx := x }
  | .ECX => .ok { s with regs.rcx := replaceLow32 s.regs.rcx x }
  | .RDX => .ok { s with regs.rdx := x }
  | .EDX => .ok { s with regs.rdx := replaceLow32 s.regs.rdx x }
  | .RDI => .ok { s with regs.rdi := x }
  | .RSI => .ok { s with regs.rsi := x }
  | .ESI => .ok { s with regs.rsi := replaceLow32 s.regs.rsi x }
  | .R8 => .ok { s with regs.r8 := x }
  | .R8D => .ok { s with regs.r8 := replaceLow32 s.regs.r8 x }
  | .R9 => .ok { s with regs.r9 := x }
  | .R9D => .ok { s with regs.r9 := replaceLow32 s.regs.r9 x }
  | .CF => .ok { s with regs.cf := x }
  | .OF => .ok { s with regs.of_ := x }
  | .SF => .ok { s with regs.sf := x }
  | .ZF => .ok { s with regs.zf := x }
  | .PF => .ok { s with regs.pf := x }
  | .u i n =>
    if i % 8 == 0 && n ∈ [1, 4, 8] then .ok { s with temps := (i, n, x) :: s.temps }
    else .error .badWidth
  | .k .. => .error .badOperand
  | .AL | .CL | .DL | .SIL | .R8B | .RSP | .RIP => .error .unsupported

inductive Flow where
  | next (pc : Nat) (regs : Regs) (caller : State)
  | done (regs : Regs) (caller : State)

def executeOps (l : Layout) (fallthrough : Nat) : List Op → Scratch → State → Except Fault Flow
  | [], s, caller => .ok (.next fallthrough s.regs caller)
  | .unary op dst a :: rest, s, caller => do
    unless op.widths dst.size a.size do throw .badWidth
    let v := op.eval dst.size a.size (← s.read a)
    executeOps l fallthrough rest (← s.write dst v) caller
  | .binary op dst a b :: rest, s, caller => do
    unless op.widths dst.size a.size b.size do throw .badWidth
    let v := op.eval a.size (← s.read a) (← s.read b)
    executeOps l fallthrough rest (← s.write dst v) caller
  | .LOAD_RAM dst addr :: rest, s, caller => do
    unless dst.size == 1 && addr.size == 8 do throw .badWidth
    let (v, caller) ← load l caller (← s.read addr)
    executeOps l fallthrough rest (← s.write dst v) caller
  | .STORE_RAM addr src :: rest, s, caller => do
    unless addr.size == 8 do throw .badWidth
    let caller ← store l caller (← s.read addr) src.size (← s.read src)
    executeOps l fallthrough rest s caller
  | [.CBRANCH target cond], s, caller => do
    unless cond.size == 1 do throw .badWidth
    let pc := if (← s.read cond) = 0 then fallthrough else target
    return .next pc s.regs caller
  | [.BRANCH target], s, caller => .ok (.next target s.regs caller)
  | _, _, _ => .error .unsupported

/-- Only this complete return sequence represents valid caller linkage.
The address load and stack increment are outside the data observation. -/
def Instr.step (i : Instr) (l : Layout) (r : Regs) (caller : State) : Except Fault Flow :=
  match i.ops with
  | [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] =>
    .ok (.done r caller)
  | _ => executeOps l (i.pc + i.size) i.ops ⟨r, []⟩ caller

/-- Fuel counts instruction markers, including padding traversed and the return. -/
def execute (instructions : List Instr) (l : Layout) :
    Nat → Nat → Regs → State → Except Fault (Regs × State)
  | 0, _, _, _ => .error .exhausted
  | n + 1, pc, r, caller => do
    let some i := instructions.find? (·.pc == pc) | throw .badPC
    match ← i.step l r caller with
    | .done final s => return (final, s)
    | .next addr regs s => execute instructions l n addr regs s

end Silmaril.Machine.Ghidra.Varint.Codec
