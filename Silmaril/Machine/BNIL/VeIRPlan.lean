module

public import Silmaril.Machine.BNIL.VeIRCore

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR

open VeIRCore

def opcode : Binary → BinOp
  | .add => .add | .sub => .sub | .and => .and | .or => .or | .xor => .xor
  | .shl => .shl | .lshr => .lshr | .ashr => .ashr
  | _ => .add

def predicate : Binary → Pred
  | .eq => .eq | .ne => .ne | .slt => .slt | .sle => .sle | .sgt => .sgt | .sge => .sge
  | .ult => .ult | .ule => .ule | .ugt => .ugt | .uge => .uge
  | _ => .eq

/-- A count with this width cannot encode an overshift. -/
def shortShift (rhsWidth width : Nat) : Bool := rhsWidth < 7 && (1 <<< rhsWidth) ≤ width

namespace Plan

open VeIRCore

/-- Straight-line templates. All nonconstant inputs are loads from a single
    arena. The width index records the type of the generated LLVM result. -/
inductive Scalar : Width → Type where
  | lit (w : Width) (n : UInt64) : Scalar w
  | bin {w : Width} (op : BinOp) (a b : Scalar w) : Scalar w
  | cmp {w : Width} (pred : Pred) (a b : Scalar w) : Scalar w1
  | mux {w : Width} (c : Scalar w1) (a b : Scalar w) : Scalar w
  | resize {src : Width} (dst : Width) (signed : Bool) (arg : Scalar src) : Scalar dst
  | read (addr : Scalar w64) : Scalar w64

abbrev Word := Scalar w64
abbrev Bit := Scalar w1
abbrev Write := Word × Word

def num (n : Nat) : Word := .lit w64 n.toUInt64
def cell (i : Nat) : Word := .read (num i)
def valSlot (base slot : Nat) : Nat := base + 2 * slot
def initSlot (base slot : Nat) : Nat := base + 2 * slot + 1

/-- All right-hand sides in a jump see the incoming heap, including when
    several simultaneous phi copies depend on the same incoming slot. -/
inductive Exit where
  | jump (writes : List Write) (dest : String)
  | test (cond : Bit) (yes no : String)
  | ret (words : List Word)

abbrev Graph := List (String × Exit)
end Plan
end Silmaril.Machine.BNIL.VeIR
