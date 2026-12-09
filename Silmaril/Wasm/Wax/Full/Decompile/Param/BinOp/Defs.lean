module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

/-! # A parametric profile: an exported binary integer operator over two parameters

`binOpMod t o` is the module with one final function type `[t, t] → [t]`, one function of that
type exported as `run`, and the body `local.get 0; local.get 1; t.o`. Here `t` is `i32` or
`i64`, and `o` is any integer binary operator, including the signed and unsigned forms of `div`,
`rem` and `shr`, and the rotations. Unlike the constant profiles, the body reads parameters, and
the decompiler must fold two stack operands into one expression tree.

`binOpAst t o` is the expected full Wax AST, stated with the production helpers:
```
type t_0 = fn(t, t) -> t;
#[export = "run"] fn f_0: t_0(x_0: t, x_1: t) -> t { <x_0 o x_1>; }
```
The body is `binBody o x_0 x_1`: the infix operator `Convert.intBinOp o` when it has one, and
otherwise a method call `x_0.rotl(x_1)` or `x_0.rotr(x_1)`. Names are written as the production
name functions' results (`typeName 0`, `funcName 0`, `localName 0`, `localName 1`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The exported binary operator module for type `t` and operator `o`. -/
def binOpMod (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) : Silmaril.Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩⟩]⟩]
    funcs := [Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ []
      [.localGet ⟨0, by decide⟩, .localGet ⟨1, by decide⟩, .intBinOp t o]]
    exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] }

/-- The Wax expression of `o` applied to `a` and `c`, as the decompiler writes it. -/
def binBody (o : Silmaril.Wasm.IntBinOp) (a c : Instr Loc) : Instr Loc :=
  match Convert.intBinOp o with
  | some b => Convert.mk (.binOp (Convert.L b) a c)
  | none => Convert.method (if o == .rotl then "rotl" else "rotr") a [c]

/-- The expected AST of `binOpMod t o`. -/
def binOpAst (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) : Module Loc :=
  let vt := Convert.numType (.int t)
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[Convert.L (none, vt), Convert.L (none, vt)], [vt]⟩, none, true, none, none⟩ :
        SubType))]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[Convert.L (some (Convert.ident (Convert.localName 0)), vt),
      Convert.L (some (Convert.ident (Convert.localName 1)), vt)], [vt]⟩)
    (none, [binBody o (Convert.mk (.get (Convert.ident (Convert.localName 0))))
      (Convert.mk (.get (Convert.ident (Convert.localName 1))))])
    [Convert.stringAttr "export" "run"])]

end Silmaril.Wasm.Wax.Full.Decompile.Param
