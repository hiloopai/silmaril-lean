module

public import Silmaril.Machine.Ghidra.Varint.Codec.PCode
public import Silmaril.SSA.Sail.Defs

/-! Fixed-width scalar semantics for the SQLite codec. The Sail dialect
supplies five binary operations. The remaining primitives use Lean's
bitvectors. Widths at the interface are in bytes. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Backends.Codec.Scalar

open Varint.Codec
open Silmaril.Sail.BitVec (BinOp)

/-- Return the unsigned value, including the high bits of a sign extension. -/
def unary (op : Unary) (dst bytes a : Nat) : Nat :=
  let x := BitVec.ofNat (8 * bytes) a
  match op with
  | .COPY => x.toNat
  | .INT_ZEXT => (x.zeroExtend (8 * dst)).toNat
  | .INT_SEXT => (x.signExtend (8 * dst)).toNat
  | .BOOL_NEGATE => if x = 0 then 1 else 0
  | .POPCOUNT => x.cpop.toNat

/-- Test the entire unsigned shift count before shifting. Its width can
differ from the left operand's width. -/
def binary (op : Binary) (bytes a b : Nat) : Nat :=
  let w := 8 * bytes
  let x := BitVec.ofNat w a
  let y := BitVec.ofNat w b
  match op with
  | .INT_ADD => (BinOp.addi.denote x y).toNat
  | .INT_SUB => (BinOp.subi.denote x y).toNat
  | .INT_MULT => (x * y).toNat
  | .INT_AND => (BinOp.andi.denote x y).toNat
  | .INT_OR => (BinOp.ori.denote x y).toNat
  | .INT_XOR => (BinOp.xori.denote x y).toNat
  | .INT_RIGHT => if b < w then (x >>> b).toNat else 0
  | .INT_LEFT => if b < w then (x <<< b).toNat else 0
  | .INT_EQUAL => if x = y then 1 else 0
  | .INT_NOTEQUAL => if x = y then 0 else 1
  | .INT_LESS => if x.ult y then 1 else 0
  | .INT_SLESS => if x.slt y then 1 else 0
  | .INT_CARRY => if x.uaddOverflow y then 1 else 0
  | .INT_SCARRY => if x.saddOverflow y then 1 else 0
  | .INT_SBORROW => if x.ssubOverflow y then 1 else 0
  | .BOOL_OR => if x = 0 ∧ y = 0 then 0 else 1

end Silmaril.Machine.Ghidra.Backends.Codec.Scalar
