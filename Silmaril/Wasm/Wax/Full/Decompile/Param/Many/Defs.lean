module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Two.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Function `i`'s index as a 32-bit index (exact when `i < 2 ^ 32`). -/
def fidx (i : Nat) : Silmaril.Wasm.FuncIdx := ⟨Convert.idx i⟩

/-- A constant function of type 0 with body `i32.const b`. -/
def constFn (b : BitVec 32) : Silmaril.Wasm.Func := Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 b]

/-- Exported `() → i32` constant functions: function `i` returns the second component of `fs[i]`
and is exported under its first component, in function order. -/
def manyConstI32 (fs : List (String × BitVec 32)) : Silmaril.Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[], [.num (.int .i32)]⟩⟩]⟩]
    funcs := fs.map fun p => constFn p.2
    exports := fs.zipIdx.map fun (p, i) => ⟨p.1, .func (fidx i)⟩ }

/-- Its expected AST: the type field, then each function's field in order. -/
def manyConstAst (fs : List (String × BitVec 32)) : Module Loc :=
  Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]) ::
    fs.zipIdx.map fun (p, i) => constFnField i (Convert.intLit .i32 p.2) p.1

end Silmaril.Wasm.Wax.Full.Decompile.Param
