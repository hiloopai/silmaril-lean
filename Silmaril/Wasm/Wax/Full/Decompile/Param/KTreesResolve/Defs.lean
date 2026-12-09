module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # The lowered `ktreesAst`-profile module, and its function index space

`ktreesLowered fs` models the text-level target module that production lowering is expected to
produce for `ktreesAst fs`. It is a model only. That production `Lower.lowerModule` produces it
is the separate obligation `Task.lowerKTrees fs`, which nothing here assumes or proves.
`KTreesResolve.Tests` checks the agreement on samples.

* `tcall j`: the lowered direct call `call $f_j`, by name.
* `KTree.tcode`: the post-order text code of a tree. Parameters, constants and operators are as
  in `CTree.tcode`, and a call `call j a b` is the code of `a`, then of `b`, then `tcall j`.
* `ktypeField t`: the type field `type $t_k = (T, T) → T`, with `t_0` for `i32` and `t_1` for
  `i64`.
* `kfnLowered i f name`: function `i` is named `$f_i`, uses its width's type with parameters
  `$x_0` and `$x_1`, has no locals, has body `f.2.tcode`, and is exported as `name`.
* `ktreesLowered fs`: both type fields, then every function in index order.
* `fnSpace n`: the function index space `[f_0, …, f_(n-1)]`. This is the space production
  `Resolve.spaces` builds from `n` function fields named by `Convert.funcName`, with no function
  imports.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The lowered direct call `call $f_j`. -/
def tcall (j : Nat) : Target.TInstr := .call (.id (Convert.funcName j))

/-- The post-order text code of a constant tree with direct calls. -/
def KTree.tcode {t : Silmaril.Wasm.IntType} : KTree t → List Target.TInstr
  | .param k => [.localGet (.id (Convert.localName k.val))]
  | .lit b => [.const (tconst t b)]
  | .bin o a b => a.tcode ++ b.tcode ++ [.binOp (tnum t o)]
  | .call j a b => a.tcode ++ b.tcode ++ [tcall j]

/-- The type field of width `t`. -/
def ktypeField (t : Silmaril.Wasm.IntType) : Target.Text.ModuleField :=
  .types #[(some (Convert.typeName (tyNum t)),
    { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
      supertype := none, final := true, descriptor := none, describes := none })]

/-- The lowered field of function `i`. -/
def kfnLowered (i : Nat) (f : KFn) (name : String) : Target.Text.ModuleField :=
  .func (some (Convert.funcName i))
    (some (.id (Convert.typeName (tyNum f.1))), some { params := #[(some (Convert.localName 0),
      tval f.1), (some (Convert.localName 1), tval f.1)], results := #[tval f.1] })
    [] f.2.tcode [name] none

/-- The lowered module of the profile. -/
def ktreesLowered (fs : List (String × KFn)) : Target.Text.Module :=
  { name := none
    fields := ktypeField .i32 :: ktypeField .i64 ::
      fs.zipIdx.map fun (p, i) => kfnLowered i p.2 p.1 }

/-- The function index space `[f_0, …, f_(n-1)]`. -/
def fnSpace (n : Nat) : Resolve.Space :=
  ((List.range n).map fun i => some (Convert.funcName i)).toArray

/-- **The lowering obligation**: production lowering of anything equal to `ktreesAst fs` up to
locations is `ktreesLowered fs`. It is stated for every such `p`, not only for `ktreesAst fs`
itself, because `RoundTrip.pipeline` lowers the freshly parsed AST, whose locations are the
parser's. -/
def Task.lowerKTrees (fs : List (String × KFn)) : Prop :=
  ∀ p, SameUpToLoc p (ktreesAst fs) → Lower.lowerModule p = .ok (ktreesLowered fs)

end Silmaril.Wasm.Wax.Full.Decompile.Param
