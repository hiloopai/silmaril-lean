module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Instr.Defs

@[expose] public section

/-! # Atomic memory instructions (threads proposal)

The table of `src/lib-wasm/atomics.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/atomics.ml)
at commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`: every atomic operation with its
`0xFE`-prefixed sub-opcode and WAT mnemonic. `atomic.fence` (`0xFE 0x03 0x00`) has no
memory operand and is handled by the encoder.

The table lists only the operations that exist: an `AtomicOp` such as
`i32.atomic.load32_u` is representable but has no sub-opcode (`opcode? = none`).
`Thms` proves that `opcode?` and `ofOpcode?` are mutually inverse on the table.
-/

namespace Silmaril.Wasm.Wax.Full.Target.Atomics

/-- `variants`: the (type, width) sequence shared by the load, store and
read-modify-write blocks, in binary order. -/
def variants : List (IntKind × Option NarrowWidth) :=
  [(.i32, none), (.i64, none), (.i32, some .w8), (.i32, some .w16),
   (.i64, some .w8), (.i64, some .w16), (.i64, some .w32)]

/-- `rmw_ops`, in binary order. -/
def rmwOps : List AtomicRmwOp := [.add, .sub, .and, .or, .xor, .xchg, .cmpxchg]

/-- `table`: every `(sub-opcode, op)` pair, generated from the regular layout. -/
def table : List (Nat × AtomicOp) :=
  [(0x00, .notify), (0x01, .wait .i32), (0x02, .wait .i64)]
  ++ (variants.zipIdx.map fun ((t, w), i) => (0x10 + i, .load t w))
  ++ (variants.zipIdx.map fun ((t, w), i) => (0x17 + i, .store t w))
  ++ (rmwOps.zipIdx.flatMap fun (op, j) =>
        variants.zipIdx.map fun ((t, w), i) => (0x1E + j * 7 + i, .rmw op t w))

/-- `opcode`: the sub-opcode of an existing atomic operation. -/
def opcode? (op : AtomicOp) : Option Nat :=
  (table.find? (·.2 == op)).map (·.1)

/-- `of_opcode`. -/
def ofOpcode? (code : Nat) : Option AtomicOp :=
  (table.find? (·.1 == code)).map (·.2)

def typeStr : IntKind → String | .i32 => "i32" | .i64 => "i64"
def widthStr : NarrowWidth → String | .w8 => "8" | .w16 => "16" | .w32 => "32"
def rmwStr : AtomicRmwOp → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"
  | .xchg => "xchg" | .cmpxchg => "cmpxchg"

/-- `name`: the WAT mnemonic. -/
def name : AtomicOp → String
  | .notify => "memory.atomic.notify"
  | .wait .i32 => "memory.atomic.wait32"
  | .wait .i64 => "memory.atomic.wait64"
  | .load t none => typeStr t ++ ".atomic.load"
  | .load t (some w) => typeStr t ++ ".atomic.load" ++ widthStr w ++ "_u"
  | .store t none => typeStr t ++ ".atomic.store"
  | .store t (some w) => typeStr t ++ ".atomic.store" ++ widthStr w
  | .rmw op t none => typeStr t ++ ".atomic.rmw." ++ rmwStr op
  | .rmw op t (some w) => typeStr t ++ ".atomic.rmw" ++ widthStr w ++ "." ++ rmwStr op ++ "_u"

end Silmaril.Wasm.Wax.Full.Target.Atomics
