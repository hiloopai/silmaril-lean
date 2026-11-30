module

public import Silmaril.X86.BufferLeaf.Defs

/-! # A four-byte data path for buffer leaves

This IR describes values read from and written to the four-byte buffer. It
shares the width and byte order of the machine contract. The machine rules
supply the mapping, access trace, frame and RET obligations.
-/

@[expose] public section

namespace Silmaril.X86.BufferLeaf.IR

open Silmaril.X86 (Byte)

inductive Expr where
  | arg
  | loadByte (index : Fin 4)
  | loadLE
  | shl (value : Expr) (count : Nat)
  | or (left right : Expr)
  | bswap (value : Expr)
  deriving DecidableEq

/-- All expression results and shifts have width 32. A byte load zero-extends. -/
def Expr.eval (buf : Fin 4 → Byte) (arg : BitVec 32) : Expr → BitVec 32
  | .arg => arg
  | .loadByte i => (buf i).setWidth 32
  | .loadLE => packBE (buf 3) (buf 2) (buf 1) (buf 0)
  | .shl x n => x.eval buf arg <<< n
  | .or x y => x.eval buf arg ||| y.eval buf arg
  | .bswap x => Ext.byteSwap32 (x.eval buf arg)

inductive Body where
  | result (value : Expr)
  | storeLE (value : Expr)
  deriving DecidableEq

inductive Outcome where
  | result (value : BitVec 32)
  | store (bytes : List Byte)

/-- A store result lists the bytes in increasing address order. -/
def Body.eval (body : Body) (buf : Fin 4 → Byte) (arg : BitVec 32) : Outcome :=
  match body with
  | .result x => .result (x.eval buf arg)
  | .storeLE x => .store (Ext.leBytes ((x.eval buf arg).setWidth 64) 4)

def recipe : Rule → Body
  | .get4 => .result (.bswap .loadLE)
  | .put4 => .storeLE (.bswap .arg)

def shiftOrGet : Body :=
  .result (.or (.or (.or (.shl (.loadByte 0) 24) (.shl (.loadByte 1) 16))
    (.shl (.loadByte 2) 8)) (.loadByte 3))

/-- The read result or stored bytes required by the same endian contract. -/
def expected (rule : Rule) (buf : Fin 4 → Byte) (arg : BitVec 32) : Outcome :=
  match rule with
  | .get4 => .result (packBE (buf 0) (buf 1) (buf 2) (buf 3))
  | .put4 => .store (unpackBE arg)

def Implements (body : Body) (rule : Rule) : Prop :=
  ∀ buf arg, body.eval buf arg = expected rule buf arg

end Silmaril.X86.BufferLeaf.IR
