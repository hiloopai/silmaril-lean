module

public import Silmaril.Machine.Ghidra.Varint.PCode
public import Silmaril.SSA.Sail.Defs

/-! Fixed-width scalar semantics for lowered p-code. The Sail dialect supplies
modular addition, subtraction and bitwise operators. The remaining primitives
use Lean's bitvectors. Widths at the interface are in bytes. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Backends.Scalar

open Silmaril.Sail.BitVec (BinOp)

/-- The result is unsigned, so a zero extension preserves its value. -/
def unary (op : Varint.Unary) (bytes a : Nat) : Nat :=
  let x := BitVec.ofNat (8 * bytes) a
  match op with
  | .COPY | .INT_ZEXT => x.toNat
  | .BOOL_NEGATE => (BinOp.xori.denote x 1).toNat
  | .POPCOUNT => x.cpop.toNat

/-- Only the shift count may differ in width from the left operand.
Use the entire unsigned count, including when it exceeds the word size. -/
def binary (op : Varint.Binary) (bytes a b : Nat) : Nat :=
  let x := BitVec.ofNat (8 * bytes) a
  let y := BitVec.ofNat (8 * bytes) b
  match op with
  | .INT_ADD => (BinOp.addi.denote x y).toNat
  | .INT_SUB => (BinOp.subi.denote x y).toNat
  | .INT_MULT => (x * y).toNat
  | .INT_AND => (BinOp.andi.denote x y).toNat
  | .INT_OR => (BinOp.ori.denote x y).toNat
  | .INT_RIGHT => (x >>> b).toNat
  | .INT_EQUAL => if x = y then 1 else 0
  | .INT_NOTEQUAL => if x = y then 0 else 1
  | .INT_SLESS => if x.slt y then 1 else 0
  | .INT_CARRY => if x.uaddOverflow y then 1 else 0
  | .INT_SCARRY => if x.saddOverflow y then 1 else 0

end Silmaril.Machine.Ghidra.Backends.Scalar
