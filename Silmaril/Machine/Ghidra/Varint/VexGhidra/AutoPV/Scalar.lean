module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Cells

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec
namespace IRSB

def operand : Cell → E
  | .slot o n => .get o (8*n)
  | .literal n x => .const (8*n) x

def parseOperand : E → Option Cell
  | .get o w => some (.slot o (w/8))
  | .const w x => some (.literal (w/8) x)
  | _ => none

inductive Value where
  | unary (u : Unary) (a : Cell)
  | binary (p : Binary) (a b : Cell)
  | load (a : Cell)
  deriving DecidableEq, Repr

def nameUnary : Unary → String
  | .COPY => "pv_copy"
  | .INT_ZEXT => "pv_int_zext"
  | .INT_SEXT => "pv_int_sext"
  | .BOOL_NEGATE => "pv_bool_negate"
  | .POPCOUNT => "pv_popcount"

def parseUnary : String → Option Unary
  | "pv_copy" => some .COPY
  | "pv_int_zext" => some .INT_ZEXT
  | "pv_int_sext" => some .INT_SEXT
  | "pv_bool_negate" => some .BOOL_NEGATE
  | "pv_popcount" => some .POPCOUNT
  | _ => none

def nameBinary : Binary → String
  | .INT_ADD => "pv_int_add"
  | .INT_SUB => "pv_int_sub"
  | .INT_MULT => "pv_int_mult"
  | .INT_AND => "pv_int_and"
  | .INT_OR => "pv_int_or"
  | .INT_XOR => "pv_int_xor"
  | .INT_RIGHT => "pv_int_right"
  | .INT_LEFT => "pv_int_left"
  | .INT_EQUAL => "pv_int_equal"
  | .INT_NOTEQUAL => "pv_int_notequal"
  | .INT_LESS => "pv_int_less"
  | .INT_SLESS => "pv_int_sless"
  | .INT_CARRY => "pv_int_carry"
  | .INT_SCARRY => "pv_int_scarry"
  | .INT_SBORROW => "pv_int_sborrow"
  | .BOOL_OR => "pv_bool_or"

def parseBinary : String → Option Binary
  | "pv_int_add" => some .INT_ADD
  | "pv_int_sub" => some .INT_SUB
  | "pv_int_mult" => some .INT_MULT
  | "pv_int_and" => some .INT_AND
  | "pv_int_or" => some .INT_OR
  | "pv_int_xor" => some .INT_XOR
  | "pv_int_right" => some .INT_RIGHT
  | "pv_int_left" => some .INT_LEFT
  | "pv_int_equal" => some .INT_EQUAL
  | "pv_int_notequal" => some .INT_NOTEQUAL
  | "pv_int_less" => some .INT_LESS
  | "pv_int_sless" => some .INT_SLESS
  | "pv_int_carry" => some .INT_CARRY
  | "pv_int_scarry" => some .INT_SCARRY
  | "pv_int_sborrow" => some .INT_SBORROW
  | "pv_bool_or" => some .BOOL_OR
  | _ => none

def standard : Binary → Nat → Option String
  | .INT_ADD, 1 => some "Iop_Add8"
  | .INT_ADD, 4 => some "Iop_Add32"
  | .INT_ADD, 8 => some "Iop_Add64"
  | .INT_SUB, 1 => some "Iop_Sub8"
  | .INT_SUB, 4 => some "Iop_Sub32"
  | .INT_SUB, 8 => some "Iop_Sub64"
  | .INT_MULT, 1 => some "Iop_Mul8"
  | .INT_MULT, 4 => some "Iop_Mul32"
  | .INT_MULT, 8 => some "Iop_Mul64"
  | .INT_AND, 1 => some "Iop_And8"
  | .INT_AND, 4 => some "Iop_And32"
  | .INT_AND, 8 => some "Iop_And64"
  | .INT_OR, 1 => some "Iop_Or8"
  | .INT_OR, 4 => some "Iop_Or32"
  | .INT_OR, 8 => some "Iop_Or64"
  | .INT_XOR, 1 => some "Iop_Xor8"
  | .INT_XOR, 4 => some "Iop_Xor32"
  | .INT_XOR, 8 => some "Iop_Xor64"
  | .INT_EQUAL, 1 => some "Iop_CmpEQ8"
  | .INT_EQUAL, 4 => some "Iop_CmpEQ32"
  | .INT_EQUAL, 8 => some "Iop_CmpEQ64"
  | .INT_NOTEQUAL, 1 => some "Iop_CmpNE8"
  | .INT_NOTEQUAL, 4 => some "Iop_CmpNE32"
  | .INT_NOTEQUAL, 8 => some "Iop_CmpNE64"
  | .INT_LESS, 4 => some "Iop_CmpLT32U"
  | .INT_LESS, 8 => some "Iop_CmpLT64U"
  | .INT_SLESS, 4 => some "Iop_CmpLT32S"
  | .INT_SLESS, 8 => some "Iop_CmpLT64S"
  | _, _ => none

def parseStandard : String → Option Binary
  | "Iop_Add8" => some .INT_ADD
  | "Iop_Add32" => some .INT_ADD
  | "Iop_Add64" => some .INT_ADD
  | "Iop_Sub8" => some .INT_SUB
  | "Iop_Sub32" => some .INT_SUB
  | "Iop_Sub64" => some .INT_SUB
  | "Iop_Mul8" => some .INT_MULT
  | "Iop_Mul32" => some .INT_MULT
  | "Iop_Mul64" => some .INT_MULT
  | "Iop_And8" => some .INT_AND
  | "Iop_And32" => some .INT_AND
  | "Iop_And64" => some .INT_AND
  | "Iop_Or8" => some .INT_OR
  | "Iop_Or32" => some .INT_OR
  | "Iop_Or64" => some .INT_OR
  | "Iop_Xor8" => some .INT_XOR
  | "Iop_Xor32" => some .INT_XOR
  | "Iop_Xor64" => some .INT_XOR
  | "Iop_CmpEQ8" => some .INT_EQUAL
  | "Iop_CmpEQ32" => some .INT_EQUAL
  | "Iop_CmpEQ64" => some .INT_EQUAL
  | "Iop_CmpNE8" => some .INT_NOTEQUAL
  | "Iop_CmpNE32" => some .INT_NOTEQUAL
  | "Iop_CmpNE64" => some .INT_NOTEQUAL
  | "Iop_CmpLT32U" => some .INT_LESS
  | "Iop_CmpLT64U" => some .INT_LESS
  | "Iop_CmpLT32S" => some .INT_SLESS
  | "Iop_CmpLT64S" => some .INT_SLESS
  | _ => none

def widening : Unary → Nat → Nat → Option String
  | .INT_SEXT, 1, 4 => some "Iop_8Sto32"
  | .INT_SEXT, 1, 8 => some "Iop_8Sto64"
  | .INT_SEXT, 4, 8 => some "Iop_32Sto64"
  | _, _, _ => none

def extend (u : Unary) (a d x : Nat) : Nat :=
  match widening u a d with
  | none => u.eval d a x
  | some name =>
    match Vex.evalOp name [(8*a,x)] with
    | .ok (_,z) => z
    | .error _ => 0

def encodeValue (n : Nat) : Value → E
  | .unary u a => if u = .COPY then operand a else
      match widening u a.size n with
      | some name => .op name [operand a]
      | none => .ccall (nameUnary u) (8*n) [operand a]
  | .binary p a b =>
    match standard p a.size with
    | some name =>
      let x := Vex.Raw.Expr.op name [operand a, operand b]
      if name.startsWith "Iop_Cmp" then .op "Iop_1Uto8" [x] else x
    | none => .ccall (nameBinary p) (8*n) [operand a, operand b]
  | .load a => .load .le 8 (operand a)

def parseValue : E → Option Value
  | .ccall name _ [x] => do return .unary (← parseUnary name) (← parseOperand x)
  | .ccall name _ [x,y] => do
    return .binary (← parseBinary name) (← parseOperand x) (← parseOperand y)
  | .op "Iop_1Uto8" [.op name [x,y]] | .op name [x,y] => do
    return .binary (← parseStandard name) (← parseOperand x) (← parseOperand y)
  | .op _ [x] => do return .unary .INT_SEXT (← parseOperand x)
  | .load .le 8 x => do return .load (← parseOperand x)
  | x => do return .unary .COPY (← parseOperand x)

def arithmetic (p : Binary) (n x y : Nat) : Nat :=
  match standard p n with
  | none => p.eval n x y
  | some name =>
    match Vex.evalOp name [(8*n,x),(8*n,y)] with
    | .ok (_,z) => z
    | .error _ => 0

def value (l : Layout) (s : Scratch) (m : State) (n : Nat) :
    Value → Except Fault (Nat × State)
  | .unary u a => do return (extend u a.size n (← fetch s a), m)
  | .binary p a b => do return (arithmetic p a.size (← fetch s a) (← fetch s b), m)
  | .load a => do load l m (← fetch s a)
