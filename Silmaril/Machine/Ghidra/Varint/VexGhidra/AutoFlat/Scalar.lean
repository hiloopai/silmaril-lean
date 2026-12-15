module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Step

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat
open Vex
open AutoVP.PCode (Frame Action Node Op)
open Codec (Layout State)

abbrev E := Raw.Expr
abbrev S := Raw.Stmt

/-- Pure scalar primitives for shapes absent from the standard operator table. -/
def helper (name : String) (w d a b : Nat) : Except Fault Nat :=
  match name with
  | "flat_identity" => .ok a
  | "flat_zero_test" => .ok (if a == 0 then 1 else 0)
  | "flat_extract" => .ok (a / 256^b % bitMod (max 8 d))
  | "flat_truncate" => .ok (a % bitMod w)
  | "flat_sign_extend" => .ok (if a < bitMod (w-1) then a else bitMod d - bitMod w + a)
  | "flat_sum" => .ok ((a+b) % bitMod w)
  | "flat_difference" => .ok ((a+bitMod w-b) % bitMod w)
  | "flat_product" => .ok ((a*b) % bitMod w)
  | "flat_and" => .ok (a &&& b)
  | "flat_or" => .ok (a ||| b)
  | "flat_xor" => .ok (a ^^^ b)
  | "flat_shl" => .ok ((a * 2^b) % bitMod w)
  | "flat_shr" => .ok (a / 2^b)
  | "flat_eq" => .ok (if a == b then 1 else 0)
  | "flat_ne" => .ok (if a == b then 0 else 1)
  | "flat_ult" => .ok (if a < b then 1 else 0)
  | "flat_ule" => .ok (if a ≤ b then 1 else 0)
  | "flat_slt" => .ok (if (BitVec.ofNat w a).toInt < (BitVec.ofNat w b).toInt then 1 else 0)
  | _ => .error .badNext

def helperName : String → String
  | "COPY" => "flat_identity"
  | "BOOL_NEGATE" => "flat_zero_test"
  | "SUBPIECE" => "flat_extract"
  | "INT_ZEXT" => "flat_truncate"
  | "INT_SEXT" => "flat_sign_extend"
  | "INT_ADD" => "flat_sum"
  | "INT_SUB" => "flat_difference"
  | "INT_MULT" => "flat_product"
  | "INT_AND" => "flat_and"
  | "INT_OR" => "flat_or"
  | "INT_XOR" => "flat_xor"
  | "INT_LEFT" => "flat_shl"
  | "INT_RIGHT" => "flat_shr"
  | "INT_EQUAL" => "flat_eq"
  | "INT_NOTEQUAL" => "flat_ne"
  | "INT_LESS" => "flat_ult"
  | "INT_LESSEQUAL" => "flat_ule"
  | "INT_SLESS" => "flat_slt"
  | _ => "flat_invalid"

def native : String → Nat → Option String
  | "INT_ADD", 8 => some "Iop_Add8"
  | "INT_ADD", 32 => some "Iop_Add32"
  | "INT_ADD", 64 => some "Iop_Add64"
  | "INT_SUB", 8 => some "Iop_Sub8"
  | "INT_SUB", 32 => some "Iop_Sub32"
  | "INT_SUB", 64 => some "Iop_Sub64"
  | "INT_MULT", 8 => some "Iop_Mul8"
  | "INT_MULT", 32 => some "Iop_Mul32"
  | "INT_MULT", 64 => some "Iop_Mul64"
  | "INT_AND", 8 => some "Iop_And8"
  | "INT_AND", 32 => some "Iop_And32"
  | "INT_AND", 64 => some "Iop_And64"
  | "INT_OR", 8 => some "Iop_Or8"
  | "INT_OR", 32 => some "Iop_Or32"
  | "INT_OR", 64 => some "Iop_Or64"
  | "INT_XOR", 8 => some "Iop_Xor8"
  | "INT_XOR", 32 => some "Iop_Xor32"
  | "INT_XOR", 64 => some "Iop_Xor64"
  | "INT_EQUAL", 8 => some "Iop_CmpEQ8"
  | "INT_EQUAL", 32 => some "Iop_CmpEQ32"
  | "INT_EQUAL", 64 => some "Iop_CmpEQ64"
  | "INT_NOTEQUAL", 8 => some "Iop_CmpNE8"
  | "INT_NOTEQUAL", 32 => some "Iop_CmpNE32"
  | "INT_NOTEQUAL", 64 => some "Iop_CmpNE64"
  | "INT_LESS", 32 => some "Iop_CmpLT32U"
  | "INT_LESS", 64 => some "Iop_CmpLT64U"
  | "INT_LESSEQUAL", 64 => some "Iop_CmpLE64U"
  | "INT_SLESS", 32 => some "Iop_CmpLT32S"
  | "INT_SLESS", 64 => some "Iop_CmpLT64S"
  | _, _ => none

def widen : String → Nat → Nat → Option String
  | "INT_ZEXT", 8, 32 => some "Iop_8Uto32"
  | "INT_ZEXT", 8, 64 => some "Iop_8Uto64"
  | "INT_ZEXT", 32, 64 => some "Iop_32Uto64"
  | "INT_SEXT", 8, 32 => some "Iop_8Sto32"
  | "INT_SEXT", 8, 64 => some "Iop_8Sto64"
  | "INT_SEXT", 32, 64 => some "Iop_32Sto64"
  | _, _, _ => none

def scalar (src : String) (w d : Nat) : E :=
  if src = "COPY" then .tmp 1 else
  match native src w with
  | some name => .op name [.tmp 1,.tmp 0]
  | none => match widen src w d with
    | some name => .op name [.tmp 1]
    | none => .ccall (helperName src) d [.tmp 1,.tmp 0]

def compute (w a b : Nat) : E → Except Fault Nat
  | .op name [.tmp 1] => do return (← evalOp name [(w,a)]).2
  | .tmp 1 => .ok a
  | .op name [.tmp 1,.tmp 0] => do return (← evalOp name [(w,a),(w,b)]).2
  | .ccall name d [.tmp 1,.tmp 0] => helper name w d a b
  | _ => .error .badNext
