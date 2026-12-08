module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFunc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainBytes.Defs

@[expose] public section

/-! # A single i64 constant function with unused plain memories -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainI64

open Silmaril.Wasm.Wax.Full

def core (ms : List Wasm.MemoryType) (b : BitVec 64) : Wasm.Module :=
  MemPlainFunc.core ms .i64 [.intConst .i64 b]

def ast (ms : List Wasm.MemoryType) (b : BitVec 64) : Module Loc :=
  MemPlainFunc.ast ms .i64 (Convert.intLit .i64 b)

def payload (ms : List Wasm.MemoryType) (b : BitVec 64) : Target.Module :=
  MemPlainFunc.payload ms .i64 [.const (.i64 b.toNat.toUInt64)]

/-- The memory vector body, including its count. The encoder omits the section when `ms = []`. -/
def memoryBody (ms : List Wasm.MemoryType) : List UInt8 :=
  Wasm.Binaryen.Exe.encU ms.length ++ ms.flatMap MemPlain.memBytes

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainI64
