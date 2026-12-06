module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Defs

@[expose] public section

/-! # A parametric profile: exported constant-tree functions of mixed width

`ctreesMod fs` has any number of functions, each an `i32` or `i64` constant tree over its own two
parameters. The list `fs` gives, in function order, each function's export name and its tree
`⟨t, c⟩ : CFn`. The module has a fixed two-type profile:

* types: `t_0 = (i32, i32) → i32` at index 0 and `t_1 = (i64, i64) → i64` at index 1, both
  present whatever the functions use;
* functions: function `i` has the type of its width (`tyIdx t`), no locals, and body `c.code`;
* exports: function `i` is exported under `fs[i].1`, in function order. There are no other fields.

`ctreesAst fs` is the expected Wax AST, stated explicitly from `litWax` and `CTree.wax`:

* the two type fields `t_0` and `t_1`;
* for each `i` in order, the field of function `i`: named `f_i`, typed `t_{tyIdx t}`, with
  parameters `x_0` and `x_1` of its width (each function's parameters start again at `x_0`), the
  body `c.wax`, and the export attribute `fs[i].1`.

The single-tree module `treeMod` and the constant-function module `manyConstI32` have one-type
sections, so they are not instances of this profile. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A function of the profile: its width and its constant tree. -/
abbrev CFn := (t : Silmaril.Wasm.IntType) × CTree t

/-- The function type of a width: two parameters and one result of that width. -/
def binSubType (t : Silmaril.Wasm.IntType) : Silmaril.Wasm.SubType :=
  ⟨true, [], .func ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩⟩

/-- The type index of a width in the fixed profile. -/
def tyNum : Silmaril.Wasm.IntType → Nat
  | .i32 => 0
  | .i64 => 1

/-- The type index of a width, as a Wasm index. -/
def tyIdx : Silmaril.Wasm.IntType → Silmaril.Wasm.TypeIdx
  | .i32 => ⟨⟨0, by decide⟩⟩
  | .i64 => ⟨⟨1, by decide⟩⟩

/-- The Wasm function of a profile function. -/
def cfnFunc (f : CFn) : Silmaril.Wasm.Func := Silmaril.Wasm.Func.mk (tyIdx f.1) [] f.2.code

/-- The module: the two types, then the functions, exported in order. -/
def ctreesMod (fs : List (String × CFn)) : Silmaril.Wasm.Module :=
  { types := [⟨[binSubType .i32]⟩, ⟨[binSubType .i64]⟩]
    funcs := fs.map fun p => cfnFunc p.2
    exports := fs.zipIdx.map fun (p, i) => ⟨p.1, .func (fidx i)⟩ }

/-- The expected type field `t_k` for the width `t`. -/
def binTypeField (t : Silmaril.Wasm.IntType) : Located (ModuleField Loc) :=
  let vt := Convert.numType (.int t)
  Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName (tyNum t)),
      (⟨.func ⟨[Convert.L (none, vt), Convert.L (none, vt)], [vt]⟩, none, true, none, none⟩ :
        SubType))])

/-- The expected field of function `i`, a tree `c` at width `t`, exported as `name`. -/
def ctreeFnField (i : Nat) (f : CFn) (name : String) : Located (ModuleField Loc) :=
  let vt := Convert.numType (.int f.1)
  Convert.L (.func (Convert.ident (Convert.funcName i))
    (some (Convert.ident (Convert.typeName (tyNum f.1))))
    (some ⟨[Convert.L (some (Convert.ident (Convert.localName 0)), vt),
      Convert.L (some (Convert.ident (Convert.localName 1)), vt)], [vt]⟩)
    (none, [f.2.wax]) [Convert.stringAttr "export" name])

/-- The expected AST of `ctreesMod fs`. -/
def ctreesAst (fs : List (String × CFn)) : Module Loc :=
  binTypeField .i32 :: binTypeField .i64 :: fs.zipIdx.map fun (p, i) => ctreeFnField i p.2 p.1

end Silmaril.Wasm.Wax.Full.Decompile.Param
