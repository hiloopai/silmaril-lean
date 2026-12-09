module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerItems.Thms

@[expose] public section

/-! # Owner scopes on the decompiler witnesses' function fields

The second-pass `lowerLocatedRec` on the function field of `treeAst t e` (`treeField t e`, every
tree and width) and of `constAst b` (`constAstFuncField b`, every literal), with owner scopes, is
`Lower.FuncOwner.funcStep`: one symbolic `Elab.run` of the body, with no owner replay. These
follow from `Lower.FuncOwner.lowerField_func_owner` and the `LowerItems` facts. They differ
from non-owner lowering only in the elaboration globals and the provenance piece. For the
operator tree, `lowerLocatedRec_treeField_owner_dropProv` states that agreement. Nothing here
claims that elaboration or lowering succeeds. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Lower Lower.FuncOwner

theorem treeField_eq (t : Silmaril.Wasm.IntType) (e : OpTree) :
    treeField t e = Convert.L (.func (Convert.ident (Convert.funcName 0))
      (some (Convert.ident (Convert.typeName 0))) (some (treeSign t)) (none, [e.wax])
      [Convert.stringAttr "export" "run"]) := rfl

theorem lowerLocatedRec_treeField_owner (t : Silmaril.Wasm.IntType) (e : OpTree)
    (st : FieldState) (C : FieldCtx) (os : OwnerScopes)
    (hown : C.opts.owners = some os) (hg : C.globalsOnly = false) :
    lowerLocatedRec (treeField t e) st C =
      funcStep (treeField t e) (Convert.ident (Convert.funcName 0))
        (some (Convert.ident (Convert.typeName 0))) (some (treeSign t)) none [e.wax]
        [Convert.stringAttr "export" "run"] st C
        (rollingGlobals C.scopeImports C.selection C.allDefined) os.ownerRun := by
  rw [treeField_eq, lowerLocatedRec]
  exact lowerField_func_owner _ _ _ _ _ _ _ _ st C os hown hg (treeField_body_instrItems e)

theorem constAst_getElem_one (b : BitVec 32) : (constAst b)[1]? = some (constAstFuncField b) := rfl

theorem lowerLocatedRec_constAstFuncField_owner (b : BitVec 32)
    (st : FieldState) (C : FieldCtx) (os : OwnerScopes)
    (hown : C.opts.owners = some os) (hg : C.globalsOnly = false) :
    lowerLocatedRec (constAstFuncField b) st C =
      funcStep (constAstFuncField b) (Convert.ident (Convert.funcName 0))
        (some (Convert.ident (Convert.typeName 0))) (some ⟨[], [.i32]⟩) none
        [Convert.intLit .i32 b] [Convert.stringAttr "export" "run"] st C
        (rollingGlobals C.scopeImports C.selection C.allDefined) os.ownerRun := by
  rw [constAstFuncField, lowerLocatedRec]
  exact lowerField_func_owner _ _ _ _ _ _ _ _ st C os hown hg (constAst_body_instrItems b)

/-- On the operator-tree field, owner and non-owner lowering agree once `prov` is cleared,
whenever the two global lists agree. -/
theorem lowerLocatedRec_treeField_owner_dropProv (t : Silmaril.Wasm.IntType) (e : OpTree)
    (st : FieldState) (C : FieldCtx) (os : OwnerScopes)
    (hown : C.opts.owners = some os) (hg : C.globalsOnly = false)
    (hglob : rollingGlobals C.scopeImports C.selection C.allDefined =
      st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g))) :
    (lowerLocatedRec (treeField t e) st C).map ({ · with prov := [] }) =
      (lowerLocatedRec (treeField t e) st
        { C with opts := { C.opts with owners := none } }).map ({ · with prov := [] }) := by
  rw [treeField_eq, lowerLocatedRec, lowerLocatedRec]
  exact lowerField_func_owner_dropProv _ _ _ _ _ _ _ _ st C os hown hg
    (treeField_body_instrItems e) hglob

end Silmaril.Wasm.Wax.Full.Decompile.Param
