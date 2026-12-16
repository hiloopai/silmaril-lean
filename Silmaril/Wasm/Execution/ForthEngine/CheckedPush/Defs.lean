module

public import Silmaril.Wasm.Modules
public import Silmaril.Wasm.Execution.ForthEngine.Defs

/-! # Standalone bounded push on the Forth engine's data lane -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.CheckedPush

abbrev i32 : ValType := .num (.int .i32)
abbrev load : Instr := .intLoad .i32 none ⟨0⟩ ⟨2, 0⟩

def check : Expr :=
  [.intConst .i32 4, load, .localGet ⟨0⟩, .intRelOp .i32 (.lt .unsigned)]

/-- Prepare both writes, then commit the data cell before the depth. -/
def commit : Expr :=
  [.intConst .i32 4, .intConst .i32 4, load, .intConst .i32 1, .intBinOp .i32 .add,
   .intConst .i32 4, load, .intConst .i32 16, .intBinOp .i32 .mul, .localGet ⟨1⟩,
   .intStore .i32 none ⟨0⟩ ⟨2, 24⟩, .intStore .i32 none ⟨0⟩ ⟨2, 0⟩,
   .intConst .i32 Status.ok.code]

def refuse : Expr := [.intConst .i32 Status.dataLimit.code]

def push : Func := ⟨⟨0⟩, [], check ++ [.if_ (.value i32) commit refuse]⟩

def memory : MemoryType := ⟨.i32, ⟨1, none⟩⟩

/-- Arguments are the logical limit and the value. Memory is exported for
inspection in this example. Capacity must already be available on success. -/
def fixture : Wasm.Module where
  types := [⟨[⟨true, [], .func ⟨[i32, i32], [i32]⟩⟩]⟩]
  memories := [memory]
  funcs := [push]
  exports := [⟨"push", .func ⟨0⟩⟩, ⟨"memory", .memory ⟨0⟩⟩]

/-- Core module, 93 bytes. SHA-256
`c658dd1666ac4ab5487d5342d741b6dbd4644998359e64d2da7c8162aa6fbeaf`. -/
def bytes : ByteArray := ⟨#[
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x60,
  0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x02, 0x01, 0x00, 0x05, 0x03, 0x01,
  0x00, 0x01, 0x07, 0x11, 0x02, 0x04, 0x70, 0x75, 0x73, 0x68, 0x00, 0x00,
  0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x0a, 0x2e, 0x01,
  0x2c, 0x00, 0x41, 0x04, 0x28, 0x02, 0x00, 0x20, 0x00, 0x49, 0x04, 0x7f,
  0x41, 0x04, 0x41, 0x04, 0x28, 0x02, 0x00, 0x41, 0x01, 0x6a, 0x41, 0x04,
  0x28, 0x02, 0x00, 0x41, 0x10, 0x6c, 0x20, 0x01, 0x36, 0x02, 0x18, 0x36,
  0x02, 0x00, 0x41, 0x00, 0x05, 0x41, 0x7c, 0x0b, 0x0b
]⟩

end Silmaril.Wasm.Execution.ForthEngine.CheckedPush
