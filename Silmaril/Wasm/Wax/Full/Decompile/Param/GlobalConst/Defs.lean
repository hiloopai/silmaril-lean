module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs

@[expose] public section

/-! # One immutable `i32` constant global, read by `run`

`gConstI32 b` is the smallest module with a defined global:
* one final function type `t_0 = () → i32`;
* one immutable `i32` global `g_0`, initialized to `i32.const b`;
* one function `f_0 : t_0` whose body is `global.get 0`;
* the function exported as `"run"`.

`gConstAst b` is the Wax AST production `decompile` writes for it, with production names
(`t_0`, `g_0`, `f_0`). The global field carries no mutability flag (`const`), its type is
`i32`, and its initializer is the unascribed literal (`Convert.unascribe`). The function's
body is the single expression `g_0`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The module. -/
def gConstI32 (b : BitVec 32) : Silmaril.Wasm.Module where
  types := [⟨[⟨true, [], .func ⟨[], [.num (.int .i32)]⟩⟩]⟩]
  globals := [⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 b]⟩]
  funcs := [Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [.globalGet ⟨⟨0, by decide⟩⟩]]
  exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩]

/-- Its Wax AST, as production writes it. -/
def gConstAst (b : BitVec 32) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i32)
    (Convert.unascribe (Convert.intLit .i32 b)) []),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i32]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

end Silmaril.Wasm.Wax.Full.Decompile.Param
