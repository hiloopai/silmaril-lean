module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs

@[expose] public section

/-! # Two exported constant functions

`twoConstI32 b₁ b₂` is the smallest multi-function profile:
- one final function type `t_0 = [] → [i32]`, at type index 0;
- two functions of that type, `f_0` (function index 0) with body `i32.const b₁` and `f_1`
  (function index 1) with body `i32.const b₂`;
- two exports, in this order: `"a"` for function 0 and `"b"` for function 1;
- no imports or other sections.

This order is the one the decompiler reproduces: the type, then the functions in index order, each
carrying its exports as attributes, so that the export section of the recompiled module is in
field order. `twoConstAst` is the expected AST and `twoConstText` its rendered source, with both
literal texts as parameters. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Two exported `() → i32` constant functions sharing one type. -/
def twoConstI32 (b₁ b₂ : BitVec 32) : Silmaril.Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[], [.num (.int .i32)]⟩⟩]⟩]
    funcs := [Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 b₁],
              Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 b₂]]
    exports := [⟨"a", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"b", .func ⟨⟨1, by decide⟩⟩⟩] }

/-- The field of function `i`, of type `t_0`, with body literal `lit` and export name `name`. -/
def constFnField (i : Nat) (lit : Instr Loc) (name : String) : Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident (Convert.funcName i)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i32]⟩) (none, [lit]) [Convert.stringAttr "export" name])

/-- The expected AST of `twoConstI32`, with body literals `l₁` and `l₂`. -/
def twoConstAst (l₁ l₂ : Instr Loc) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]),
   constFnField 0 l₁ "a", constFnField 1 l₂ "b"]

/-- The rendered source of `twoConstAst`, with literal texts `s₁` and `s₂`. -/
def twoConstText (s₁ s₂ : String) : String :=
  "type t_0 = fn() -> i32;\n#[export = \"a\"]\nfn f_0: t_0() -> i32 {\n    " ++ s₁ ++
    ";\n}\n#[export = \"b\"]\nfn f_1: t_0() -> i32 {\n    " ++ s₂ ++ ";\n}\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param
