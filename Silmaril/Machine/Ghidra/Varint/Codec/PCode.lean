module

public import Silmaril.Machine.Ghidra.Varint.Codec.Memory

/-! The closed vocabulary of the raw codec lift. Widths are in bytes.
Register names identify the exact register-space slices checked by the generator. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Codec

inductive Varnode where
  | RAX | EAX | AL | RCX | ECX | CL | RDX | EDX | DL
  | RDI | RSI | ESI | SIL | R8 | R8D | R8B | R9 | R9D
  | RSP | RIP | CF | OF | SF | ZF | PF
  | u (offset bytes : Nat)
  | k (bytes value : Nat)
  deriving DecidableEq, Repr

def Varnode.size : Varnode → Nat
  | .u _ n | .k n _ => n
  | .RAX | .RCX | .RDX | .RDI | .RSI | .R8 | .R9 | .RSP | .RIP => 8
  | .EAX | .ECX | .EDX | .ESI | .R8D | .R9D => 4
  | .AL | .CL | .DL | .SIL | .R8B | .CF | .OF | .SF | .ZF | .PF => 1

inductive Unary where
  | COPY | INT_ZEXT | INT_SEXT | BOOL_NEGATE | POPCOUNT
  deriving DecidableEq, Repr

inductive Binary where
  | INT_ADD | INT_SUB | INT_MULT | INT_AND | INT_OR | INT_XOR | INT_RIGHT | INT_LEFT
  | INT_EQUAL | INT_NOTEQUAL | INT_LESS | INT_SLESS | INT_CARRY | INT_SCARRY | INT_SBORROW
  | BOOL_OR
  deriving DecidableEq, Repr

inductive Op where
  | unary (op : Unary) (dst a : Varnode)
  | binary (op : Binary) (dst a b : Varnode)
  | LOAD_RAM (dst addr : Varnode)
  | STORE_RAM (addr value : Varnode)
  | CBRANCH (target : Nat) (cond : Varnode)
  | BRANCH (target : Nat)
  | RETURN (target : Varnode)
  deriving DecidableEq, Repr

/-- A single IMARK and all its operations in SLEIGH order. -/
structure Instr where
  pc : Nat
  size : Nat
  ops : List Op
  deriving DecidableEq, Repr

inductive Entry where
  | put | helper | get
  deriving DecidableEq, Repr

def Entry.pc : Entry → Nat
  | .put => 192
  | .helper => 0
  | .get => 272

def modulus (bytes : Nat) : Nat := 2 ^ (8 * bytes)

def Unary.widths (op : Unary) (dst a : Nat) : Bool :=
  match op with
  | .COPY => dst == a
  | .INT_ZEXT | .INT_SEXT => dst > a
  | .BOOL_NEGATE => dst == 1 && a == 1
  | .POPCOUNT => dst == 1

def Binary.widths (op : Binary) (dst a b : Nat) : Bool :=
  match op with
  | .INT_LEFT | .INT_RIGHT => dst == a
  | .INT_EQUAL | .INT_NOTEQUAL | .INT_LESS | .INT_SLESS
  | .INT_CARRY | .INT_SCARRY | .INT_SBORROW => dst == 1 && a == b
  | .BOOL_OR => dst == 1 && a == 1 && b == 1
  | _ => dst == a && a == b

def Unary.eval (op : Unary) (dst bytes a : Nat) : Nat :=
  match op with
  | .COPY | .INT_ZEXT => a
  | .INT_SEXT => if a < modulus bytes / 2 then a else modulus dst - modulus bytes + a
  | .BOOL_NEGATE => if a = 0 then 1 else 0
  | .POPCOUNT => (BitVec.ofNat (8 * bytes) a).cpop.toNat

def Binary.eval (op : Binary) (bytes a b : Nat) : Nat :=
  let w := 8 * bytes
  match op with
  | .INT_ADD => (a + b) % modulus bytes
  | .INT_SUB => (a + modulus bytes - b) % modulus bytes
  | .INT_MULT => (a * b) % modulus bytes
  | .INT_AND => a &&& b
  | .INT_OR => a ||| b
  | .INT_XOR => a ^^^ b
  | .INT_RIGHT => if b < w then a / 2 ^ b else 0
  | .INT_LEFT => if b < w then a * 2 ^ b % modulus bytes else 0
  | .INT_EQUAL => if a = b then 1 else 0
  | .INT_NOTEQUAL => if a = b then 0 else 1
  | .INT_LESS => if a < b then 1 else 0
  | .INT_SLESS => if (BitVec.ofNat w a).toInt < (BitVec.ofNat w b).toInt then 1 else 0
  | .INT_CARRY => if modulus bytes ≤ a + b then 1 else 0
  | .INT_SCARRY => if (BitVec.ofNat w a).saddOverflow (BitVec.ofNat w b) then 1 else 0
  | .INT_SBORROW => if (BitVec.ofNat w a).ssubOverflow (BitVec.ofNat w b) then 1 else 0
  | .BOOL_OR => if a = 0 ∧ b = 0 then 0 else 1

end Silmaril.Machine.Ghidra.Varint.Codec
