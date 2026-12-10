module

meta import Silmaril.Wasm.Execution.ForspWasm.Defs

/-! # Executable checks through the compiler and the shared Forsp runner -/

namespace Silmaril.Wasm.Execution.ForspWasm.Examples

private meta def empty : World Unit := ⟨{}, {}⟩

/-- Test the entire top-first result stack, including the width tags. -/
private meta def returns (e : Expr) (expected : List Word) (w := empty) (xs : List Word := []) : Bool :=
  match execute? w xs e with
  | some (.done st) => st.stack == stack expected
  | _ => false

private meta def traps (e : Expr) (expected : Trap) (w := empty) : Bool :=
  match execute? w [] e with
  | some (.error fault st) => fault == expected.fault && st.stack.isEmpty
  | _ => false

-- 7 - 2 = 5. The i64 value underneath both operands survives.
#guard returns [.intConst .i32 7, .intConst .i32 2, .intBinOp .i32 .sub]
  [⟨.i32, 5⟩, ⟨.i64, 99⟩] empty [⟨.i64, 99⟩]

-- The same unsigned sum wraps in i32 and fits in i64.
#guard returns [.intConst .i32 0xffffffff, .intConst .i32 1, .intBinOp .i32 .add,
  .intConst .i64 0xffffffff, .intConst .i64 1, .intBinOp .i64 .add]
  [⟨.i64, 0x100000000⟩, ⟨.i32, 0⟩]
#guard returns [.intConst .i64 1, .intConst .i64 65, .intBinOp .i64 .shl] [⟨.i64, 2⟩]

-- A trap discards the value below the operands and prevents the final push.
#guard traps [.intConst .i64 42, .intConst .i32 7, .intConst .i32 0,
  .intBinOp .i32 (.div .unsigned), .intConst .i32 99] (.int .divideByZero)
#guard traps [.intConst .i64 0x8000000000000000, .intConst .i64 (-1),
  .intBinOp .i64 (.div .signed)] (.int .overflow)
#guard returns [.intConst .i64 0x8000000000000000, .intConst .i64 (-1),
  .intBinOp .i64 (.rem .signed)] [⟨.i64, 0⟩]

-- Static rejection, distinct from a runtime trap.
#guard (execute? empty [] [.intBinOp .i64 .mul]).isNone
#guard (execute? empty [] [.intConst .i32 5, .intConst .i64 5, .intBinOp .i32 .add]).isNone
#guard (execute? empty [] [.intConst .i32 1, .intConst .i32 0,
  .intBinOp .i32 (.div .unsigned), .drop]).isNone

-- A small raw store for execution tests. The module maps index 0 to address 1.
private meta def memory (a : AddrType) : World Unit :=
  let t : MemoryType := ⟨a, ⟨0, none⟩⟩
  let bytes := ⟨#[0x00, 0x78, 0x56, 0x34, 0x12, 0xef, 0xcd, 0xab, 0x90]⟩
  ⟨{ mems := [⟨t, .empty⟩, ⟨t, bytes⟩] }, { module := { mems := [1] } }⟩

-- Offset 1, unaligned little-endian load, then subtraction.
#guard returns [.intConst .i64 0, .intLoad .i32 none ⟨0⟩ ⟨0, 1⟩,
  .intConst .i32 8, .intBinOp .i32 .sub] [⟨.i32, 0x12345670⟩] (memory .i64)
-- Last fitting eight-byte window, then one byte too far.
#guard returns [.intConst .i32 1, .intLoad .i64 none ⟨0⟩ ⟨0, 0⟩]
  [⟨.i64, 0x90abcdef12345678⟩] (memory .i32)
#guard traps [.intConst .i32 2, .intLoad .i64 none ⟨0⟩ ⟨0, 0⟩] .outOfBounds (memory .i32)
-- The address plus offset is 2^32. Wrapping to zero would succeed.
#guard traps [.intConst .i32 0xffffffff, .intLoad .i32 none ⟨0⟩ ⟨0, 1⟩]
  .outOfBounds (memory .i32)
#guard (execute? (memory .i64) [] [.intConst .i32 1, .intLoad .i32 none ⟨0⟩ ⟨0, 0⟩]).isNone
#guard (execute? empty [] [.intConst .i32 1, .intLoad .i32 none ⟨0⟩ ⟨0, 0⟩]).isNone

end Silmaril.Wasm.Execution.ForspWasm.Examples
