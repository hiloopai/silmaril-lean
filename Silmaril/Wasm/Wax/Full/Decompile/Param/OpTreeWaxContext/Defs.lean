module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.Defs

@[expose] public section

/-! # The contexts and declarations `Source.module?` computes on Wax's rendering

For the identifier-form document `waxTree t e`, whose fields are `waxFields t e` (type field, then
function field):
* `typeCtx t`: the context the type field `(type $t_0 (func (param T T) (result T)))`
  contributes. It names type `0` `t_0` and defines it as `funcRec (treeFT t)`.
* `passCtx t`: the context of both `field?` passes of `module?`. It is the type field's
  context, then the function name `f_0`, then no implicit types.
* `funcDecls t e`: the declarations of the function field: the function and its self-export.
* `passOuts t e`: the outputs (declarations, context, uses) of `field?` on both fields.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Text.Core Silmaril.Formats.SExpEncoding

/-- The function type `[T T] → [T]`. -/
def treeFT (t : IntType) : Silmaril.Wasm.FuncType :=
  ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩

/-- The context the type field contributes. -/
def typeCtx (t : IntType) : IdCtx :=
  { types := [some "t_0"], fields := [[]], typedefs := [some (funcRec (treeFT t), 0)] }

/-- The context both `field?` passes of `module?` use. -/
def passCtx (t : IntType) : IdCtx :=
  IdCtx.concat [typeCtx t, { funcs := [some "f_0"] }] ++ implicitCtx []

/-- The declarations of the function field. -/
def funcDecls (t : IntType) (e : OpTree) : List Decl :=
  .func ⟨⟨0⟩, [], e.code t⟩ :: selfExports ["run"]

/-- The two fields of `waxTree t e`. -/
def waxFields (t : IntType) (e : OpTree) : List SExp :=
  [waxTypeTree t, listOf (waxFuncHead t ++ waxBody t e)]

/-- The outputs of `field?` on the two fields. -/
def passOuts (t : IntType) (e : OpTree) : List FieldOut :=
  [([.type (funcRec (treeFT t))], typeCtx t, []), (funcDecls t e, { funcs := [some "f_0"] }, [])]

end Silmaril.Wasm.Wax.Full.Decompile.Param
