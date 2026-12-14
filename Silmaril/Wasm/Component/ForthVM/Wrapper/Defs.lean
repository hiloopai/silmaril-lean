module

public import Silmaril.Wasm.Component.Reference.Bridge.Defs

/-! # A closed, directly lifted evaluator -/

@[expose] public section
namespace Silmaril.Wasm.ForthVMComponent.Wrapper
open Component Component.Reference

/-- Flat lowering uses two i32s. A negative i64 result can report an
interpreter error without colliding with an unsigned 32-bit stack value. -/
def evalExport : SimpleExport := ⟨"eval", ⟨[.u32, .u32], [.s64]⟩, 0⟩

/-- One import-free module with a single function export. -/
def simple (m : Wasm.Module) : Simple :=
  ⟨⟨m, [("eval", evalExport.ty.flat)]⟩, [evalExport]⟩

/-- The scalar emitter labels parameter positions `a`, `ax`, … . -/
def evalType : Types.FuncType Nat :=
  { params := [("a", .prim .u32), ("ax", .prim .u32)], result := some (.prim .s64) }

def signature : Reference.ComponentType := ⟨[], [], [], [("eval", .func evalType)]⟩

def args (code input : BitVec 32) : List Component.Val := [.u32 code, .u32 input]

/-- The reference value uses the signed, two's-complement reading. -/
def returned (v : BitVec 64) : Reference.Outcome := .returns (some [.int .s64 v.toInt])

end Silmaril.Wasm.ForthVMComponent.Wrapper
