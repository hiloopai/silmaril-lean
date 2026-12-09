module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Defs

@[expose] public section

/-! # A parametric profile: constant-tree functions with direct calls

`KTree t` extends `CTree t` with a direct call. A node `call j a b` calls function `j` on the
operands `a` and `b`, which have the same width `t`. `ktreesMod fs` is the fixed two-type module
of `ctreesMod`, with each function's body the code of its `KTree`:

* types: `t_0 = (i32, i32) → i32` and `t_1 = (i64, i64) → i64`;
* functions: function `i` has the type for its width and body `c.code`, where `call j a b` is the
  code of `a`, then the code of `b`, then `call j`;
* exports: function `i` exported as `fs[i].1`, in order (as in `ctreesMod`).

`ktreesAst fs` is the expected Wax AST: the two type fields, then function `i`'s field with body
`c.wax`, where a call is `f_j(a, b)`.

`callsOk fs` is the condition on call targets. Every `call j` in function `i`'s tree must name an
existing function (`j < fs.length`) whose width is function `i`'s width, because the call's
operands and result have that width. It is decidable, and there is no acyclicity condition: `j`
may be `i` or a later function. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- An integer expression over two parameters and constants of type `t`, with direct calls to
functions of type `(t, t) → t`. -/
inductive KTree (t : Silmaril.Wasm.IntType) where
  | param (k : Fin 2)
  | lit (b : BitVec t.width)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : KTree t)
  | call (j : Nat) (a b : KTree t)

/-- The post-order stack code of a tree. -/
def KTree.code {t : Silmaril.Wasm.IntType} : KTree t → List Silmaril.Wasm.Instr
  | .param k => [.localGet ⟨⟨k.val, by omega⟩⟩]
  | .lit b => [.intConst t b]
  | .bin o a b => a.code ++ b.code ++ [.intBinOp t o]
  | .call j a b => a.code ++ b.code ++ [.call ⟨Convert.idx j⟩]

/-- The Wax expression of a tree, as the decompiler writes it. -/
def KTree.wax {t : Silmaril.Wasm.IntType} : KTree t → Instr Loc
  | .param k => Convert.mk (.get (Convert.ident (Convert.localName k.val)))
  | .lit b => litWax t b
  | .bin o a b => binBody o a.wax b.wax
  | .call j a b =>
    Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName j)))) [a.wax, b.wax])

/-- The fold tree of a tree. -/
def KTree.term {t : Silmaril.Wasm.IntType} : KTree t → Fold.Term
  | .param k => .node (Fold.head (.localGet ⟨⟨k.val, by omega⟩⟩)) 0 [] []
  | .lit b => .node (Fold.head (.intConst t b)) 0 [] []
  | .bin o a b => .node (Fold.head (.intBinOp t o)) 0 [a.term, b.term] []
  | .call j a b => .node (Fold.head (.call ⟨Convert.idx j⟩)) 0 [a.term, b.term] []

/-- Every call target exists in the width list `ws` and has the tree's width. -/
def KTree.callsOk {t : Silmaril.Wasm.IntType} (ws : List Silmaril.Wasm.IntType) : KTree t → Bool
  | .param _ => true
  | .lit _ => true
  | .bin _ a b => a.callsOk ws && b.callsOk ws
  | .call j a b => ws[j]? == some t && a.callsOk ws && b.callsOk ws

/-- A function of the profile: its width and its tree. -/
abbrev KFn := (t : Silmaril.Wasm.IntType) × KTree t

/-- Every call in every function names an existing function of the caller's width. -/
def callsOk (fs : List (String × KFn)) : Bool :=
  fs.all fun p => p.2.2.callsOk (fs.map fun q => q.2.1)

/-- The Wasm function of a profile function. -/
def kfnFunc (f : KFn) : Silmaril.Wasm.Func := Silmaril.Wasm.Func.mk (tyIdx f.1) [] f.2.code

/-- The module: the two types, then the functions, exported in order. -/
def ktreesMod (fs : List (String × KFn)) : Silmaril.Wasm.Module :=
  { types := [⟨[binSubType .i32]⟩, ⟨[binSubType .i64]⟩]
    funcs := fs.map fun p => kfnFunc p.2
    exports := fs.zipIdx.map fun (p, i) => ⟨p.1, .func (fidx i)⟩ }

/-- The expected field of function `i`, a tree at width `t`, exported as `name`. -/
def ktreeFnField (i : Nat) (f : KFn) (name : String) : Located (ModuleField Loc) :=
  let vt := Convert.numType (.int f.1)
  Convert.L (.func (Convert.ident (Convert.funcName i))
    (some (Convert.ident (Convert.typeName (tyNum f.1))))
    (some ⟨[Convert.L (some (Convert.ident (Convert.localName 0)), vt),
      Convert.L (some (Convert.ident (Convert.localName 1)), vt)], [vt]⟩)
    (none, [f.2.wax]) [Convert.stringAttr "export" name])

/-- The expected AST of `ktreesMod fs`. -/
def ktreesAst (fs : List (String × KFn)) : Module Loc :=
  binTypeField .i32 :: binTypeField .i64 :: fs.zipIdx.map fun (p, i) => ktreeFnField i p.2 p.1

end Silmaril.Wasm.Wax.Full.Decompile.Param
