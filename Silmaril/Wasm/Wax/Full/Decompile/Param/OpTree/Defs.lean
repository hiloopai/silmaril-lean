module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BinOp.Defs

@[expose] public section

/-! # A parametric profile: any integer operator tree over two parameters

`OpTree` is the syntax of a nested integer expression over the parameters of a function of type
`[t, t] → [t]`: a leaf `param k` (`k : Fin 2`) or a node `bin o a b` for any integer binary
operator `o`. `OpTree.code t e` is its stack code in post-order: `local.get k` for a leaf, and the
code of `a`, then the code of `b`, then `t.o` for a node. Every tree is valid code of the function
type, because every value has type `t`, so the profile has no side conditions.

`treeMod t body` is the module with one final type `[t, t] → [t]`, one function with body
`body` exported as `run`, and nothing else. The profile is `treeMod t (e.code t)` for every `t`
and `e`. `OpTree.wax e` is the Wax expression the decompiler must recover: `x_k` for a leaf, and
`binBody o` of the two subexpressions for a node (an infix operator, or `rotl` / `rotr` as a
method call). `treeAst t e` is the expected full AST:
```
type t_0 = fn(t, t) -> t;
#[export = "run"] fn f_0: t_0(x_0: t, x_1: t) -> t { <OpTree.wax e>; }
```
`binOpMod t o` (`BinOp`) is the instance `bin o (param 0) (param 1)`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- An integer expression over the two parameters. -/
inductive OpTree where
  | param (k : Fin 2)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : OpTree)

/-- The post-order stack code of a tree, at integer type `t`. -/
def OpTree.code (t : Silmaril.Wasm.IntType) : OpTree → List Silmaril.Wasm.Instr
  | .param k => [.localGet ⟨⟨k.val, by omega⟩⟩]
  | .bin o a b => a.code t ++ b.code t ++ [.intBinOp t o]

/-- The Wax expression of a tree, as the decompiler writes it. -/
def OpTree.wax : OpTree → Instr Loc
  | .param k => Convert.mk (.get (Convert.ident (Convert.localName k.val)))
  | .bin o a b => binBody o a.wax b.wax

/-- The module with one exported function of type `[t, t] → [t]` and body `body`. -/
def treeMod (t : Silmaril.Wasm.IntType) (body : List Silmaril.Wasm.Instr) : Silmaril.Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩⟩]⟩]
    funcs := [Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] body]
    exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] }

/-- The expected function field for tree `e` at type `t`. -/
def treeField (t : Silmaril.Wasm.IntType) (e : OpTree) : Located (ModuleField Loc) :=
  let vt := Convert.numType (.int t)
  Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[Convert.L (some (Convert.ident (Convert.localName 0)), vt),
      Convert.L (some (Convert.ident (Convert.localName 1)), vt)], [vt]⟩)
    (none, [e.wax]) [Convert.stringAttr "export" "run"])

/-- The expected AST of `treeMod t (e.code t)`. -/
def treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) : Module Loc :=
  let vt := Convert.numType (.int t)
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[Convert.L (none, vt), Convert.L (none, vt)], [vt]⟩, none, true, none, none⟩ :
        SubType))]),
   treeField t e]

end Silmaril.Wasm.Wax.Full.Decompile.Param
