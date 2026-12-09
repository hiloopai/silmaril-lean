module

public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerItems

/-! # The lowering `.func` branch's statement items on the decompiler witnesses

`Lower.lowerFields` computes `body.flatMap Conditions.instrItems` for each function body. Under
owner scopes it elaborates the body directly when that list is empty, and it builds the
function's provenance piece from the list. Since `instrItems` is total (`Conditions.InstrItems`),
the list can be computed by equations. For the decompiler's witnesses it is `[]`:

* `intLit_instrItems`: every integer literal `Convert.intLit t b`, at either width and either
  sign;
* `OpTree.wax_instrItems`: every operator-tree expression, by induction on the tree;
* `constAst_body_instrItems` and `treeField_body_instrItems`: the exact function bodies of
  `constAst b` and `treeAst t e` (`treeField`);
* `constAst_funcBodies_instrItems` and `treeAst_funcBodies_instrItems`: the same for every
  `.func` field of each module, read off the module itself.

These are equations about this value only. They do not prove that `lowerFields` or
`lowerModule` succeeds on these modules. The provenance consumer `stmtNodes` is still
`partial`, so `stmtNodes r []` is not reduced here. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

theorem intLit_instrItems (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    instrItems (Convert.intLit t b) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerItems.intLit_instrItems t b

theorem OpTree.wax_instrItems (e : OpTree) : instrItems e.wax = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerItems.OpTree.wax_instrItems e

/-- The constant witness `constAst b`: its function body has no statement-level conditional. -/
theorem constAst_body_instrItems (b : BitVec 32) :
    [Convert.intLit .i32 b].flatMap instrItems = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerItems.constAst_body_instrItems b

/-- The operator-tree witness `treeAst t e`, for every tree and width. -/
theorem treeField_body_instrItems (e : OpTree) : [e.wax].flatMap instrItems = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerItems.treeField_body_instrItems e

theorem constAst_funcBodies_instrItems (b : BitVec 32) :
    ∀ f ∈ constAst b, ∀ n ty sig ls body attrs,
      f.desc = .func n ty sig (ls, body) attrs → body.flatMap instrItems = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerItems.constAst_funcBodies_instrItems b

theorem treeAst_funcBodies_instrItems (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∀ f ∈ treeAst t e, ∀ n ty sig ls body attrs,
      f.desc = .func n ty sig (ls, body) attrs → body.flatMap instrItems = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerItems.treeAst_funcBodies_instrItems t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
