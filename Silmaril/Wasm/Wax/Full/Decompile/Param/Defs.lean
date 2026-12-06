module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

/-! # A parametric profile: the exported `() → i32` constant, for every literal

`constI32 b` is the module with one final function type `[] → [i32]`, one function of that type
exported as `run`, and the body `i32.const b`. It has no other sections. The profile is
structural: one module for each `b : BitVec 32`, independent of whether any pipeline stage
succeeds. `RoundTrip.singleI32Const` is its member at `b = 7`.

`constAst b` is the full Wax AST stated by hand from the production helpers' outputs. It is
`type t_0 = fn() -> i32;` followed by `#[export = "run"] fn f_0: t_0() -> i32 { <literal>; }`,
where the literal is `Convert.intLit .i32 b`. The two names are written as the production
name functions' results (`Convert.typeName 0`, `Convert.funcName 0`). Their values `"t_0"` and
`"f_0"` are proved separately (`typeName_zero`, `funcName_zero`), because `Nat.repr` does not
unfold across the module boundary. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The exported `() → i32` constant module with literal `b`. -/
def constI32 (b : BitVec 32) : Silmaril.Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[], [.num (.int .i32)]⟩⟩]⟩]
    funcs := [Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 b]]
    exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] }

/-- Its expected Wax AST. -/
def constAst (b : BitVec 32) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i32]⟩)
    (none, [Convert.intLit .i32 b]) [Convert.stringAttr "export" "run"])]

end Silmaril.Wasm.Wax.Full.Decompile.Param
