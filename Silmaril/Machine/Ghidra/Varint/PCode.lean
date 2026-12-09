module

/-! Raw SLEIGH p-code used by the varint length fixture. Each instruction
starts with fresh unique-space temporaries and ends at an instruction
boundary. Varnode widths are in bytes. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint

inductive Varnode where
  | RDI | RAX | EAX | RSP | RIP
  | CF | OF | SF | PF | ZF
  | u (offset bytes : Nat)
  | k (bytes value : Nat)
  deriving DecidableEq, Repr

def Varnode.size : Varnode → Nat
  | .u _ n | .k n _ => n
  | .RDI | .RAX | .RSP | .RIP => 8
  | .EAX => 4
  | .CF | .OF | .SF | .PF | .ZF => 1

inductive Unary where
  | COPY | INT_ZEXT | BOOL_NEGATE | POPCOUNT
  deriving DecidableEq, Repr

inductive Binary where
  | INT_ADD | INT_SUB | INT_MULT | INT_AND | INT_OR | INT_RIGHT
  | INT_EQUAL | INT_NOTEQUAL | INT_SLESS | INT_CARRY | INT_SCARRY
  deriving DecidableEq, Repr

inductive Op where
  | unary (op : Unary) (dst a : Varnode)
  | binary (op : Binary) (dst a b : Varnode)
  | CBRANCH (target : Nat) (cond : Varnode)
  | LOAD_RAM (dst addr : Varnode)
  | RETURN (target : Varnode)
  deriving DecidableEq, Repr

/-- An IMARK with its complete, ordered operation list. -/
structure Instr where
  pc : Nat
  size : Nat
  ops : List Op
  deriving DecidableEq, Repr

inductive Fault where
  | badWidth | badOperand | undefinedTemp | unsupported | badPC | exhausted
  deriving DecidableEq, Repr

/-- Unsigned register contents. EAX aliases the low four bytes of RAX. -/
structure Regs where
  rdi : Nat
  rax : Nat := 0
  cf : Nat := 0
  of_ : Nat := 0
  sf : Nat := 0
  pf : Nat := 0
  zf : Nat := 0
  deriving Repr

structure Scratch where
  regs : Regs
  temps : List (Nat × Nat × Nat) := []

def modulus (bytes : Nat) : Nat := 2 ^ (8 * bytes)

def Scratch.read (s : Scratch) : Varnode → Except Fault Nat
  | .RDI => .ok s.regs.rdi
  | .RAX => .ok s.regs.rax
  | .EAX => .ok (s.regs.rax % modulus 4)
  | .CF => .ok s.regs.cf
  | .OF => .ok s.regs.of_
  | .SF => .ok s.regs.sf
  | .PF => .ok s.regs.pf
  | .ZF => .ok s.regs.zf
  | .k n x =>
    if n ∈ [1, 4, 8] && x < modulus n then .ok x else .error .badWidth
  | .u i n => do
    let some (_, size, x) := s.temps.find? (·.1 == i) | throw .undefinedTemp
    unless size == n do throw .badWidth
    return x
  | .RSP | .RIP => .error .unsupported

def Scratch.write (s : Scratch) (dst : Varnode) (x : Nat) : Except Fault Scratch :=
  match dst with
  | .RDI => .ok { s with regs.rdi := x }
  | .RAX => .ok { s with regs.rax := x }
  | .EAX => .ok { s with regs.rax := s.regs.rax / modulus 4 * modulus 4 + x }
  | .CF => .ok { s with regs.cf := x }
  | .OF => .ok { s with regs.of_ := x }
  | .SF => .ok { s with regs.sf := x }
  | .PF => .ok { s with regs.pf := x }
  | .ZF => .ok { s with regs.zf := x }
  | .u i n =>
    -- Aligned cells of at most eight bytes cannot partially overlap.
    if i % 8 == 0 && n ∈ [1, 4, 8] then .ok { s with temps := (i, n, x) :: s.temps }
    else .error .badWidth
  | .k .. => .error .badOperand
  | .RSP | .RIP => .error .unsupported

def Unary.widths (op : Unary) (dst a : Nat) : Bool :=
  match op with
  | .COPY => dst == a
  | .INT_ZEXT => dst > a
  | .BOOL_NEGATE => dst == 1 && a == 1
  | .POPCOUNT => dst == 1

def Unary.eval (op : Unary) (bytes a : Nat) : Nat :=
  match op with
  | .COPY | .INT_ZEXT => a
  | .BOOL_NEGATE => a ^^^ 1
  | .POPCOUNT => (BitVec.ofNat (8 * bytes) a).cpop.toNat

def Binary.widths (op : Binary) (dst a b : Nat) : Bool :=
  match op with
  | .INT_RIGHT => dst == a
  | .INT_EQUAL | .INT_NOTEQUAL | .INT_SLESS | .INT_CARRY | .INT_SCARRY => dst == 1 && a == b
  | _ => dst == a && a == b

def Binary.eval (op : Binary) (bytes a b : Nat) : Nat :=
  let w := 8 * bytes
  match op with
  | .INT_ADD => (a + b) % modulus bytes
  | .INT_SUB => (a + modulus bytes - b) % modulus bytes
  | .INT_MULT => (a * b) % modulus bytes
  | .INT_AND => a &&& b
  | .INT_OR => a ||| b
  | .INT_RIGHT => if b < w then a / 2 ^ b else 0
  | .INT_EQUAL => if a = b then 1 else 0
  | .INT_NOTEQUAL => if a = b then 0 else 1
  | .INT_SLESS => if (BitVec.ofNat w a).toInt < (BitVec.ofNat w b).toInt then 1 else 0
  | .INT_CARRY => if modulus bytes ≤ a + b then 1 else 0
  | .INT_SCARRY => if (BitVec.ofNat w a).saddOverflow (BitVec.ofNat w b) then 1 else 0

inductive Flow where
  | next (pc : Nat) (regs : Regs)
  | done (regs : Regs)

def executeOps (fallthrough : Nat) : List Op → Scratch → Except Fault Flow
  | [], s => .ok (.next fallthrough s.regs)
  | .unary op dst a :: rest, s => do
    unless op.widths dst.size a.size do throw .badWidth
    let v := op.eval a.size (← s.read a)
    executeOps fallthrough rest (← s.write dst v)
  | .binary op dst a b :: rest, s => do
    unless op.widths dst.size a.size b.size do throw .badWidth
    let v := op.eval a.size (← s.read a) (← s.read b)
    executeOps fallthrough rest (← s.write dst v)
  | [.CBRANCH target cond], s => do
    unless cond.size == 1 do throw .badWidth
    let pc := if (← s.read cond) = 0 then fallthrough else target
    return .next pc s.regs
  | _, _ => .error .unsupported

/-- The only memory access in the profile is the return-address load.
Abstract linkage at the function boundary only for this entire packet. -/
def Instr.step (i : Instr) (r : Regs) : Except Fault Flow :=
  match i.ops with
  | [.LOAD_RAM .RIP .RSP, .binary .INT_ADD .RSP .RSP (.k 8 8), .RETURN .RIP] =>
    .ok (.done r)
  | _ => executeOps (i.pc + i.size) i.ops ⟨r, []⟩

/-- Fuel counts IMARKs, including both the branch and the return. -/
def execute (instructions : List Instr) : Nat → Nat → Regs → Except Fault Regs
  | 0, _, _ => .error .exhausted
  | n + 1, pc, r => do
    let some i := instructions.find? (·.pc == pc) | throw .badPC
    match ← i.step r with
    | .done final => return final
    | .next addr regs => execute instructions n addr regs

end Silmaril.Machine.Ghidra.Varint
