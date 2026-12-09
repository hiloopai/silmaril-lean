module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerTreeSecond.Defs

@[expose] public section

/-! # Proofs: the second field pass on the operator-tree template

The function field is rewritten by the `LowerFuncOwner` equations. The type field is unfolded
through production `lowerField`, with `recType` left symbolic. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeSecond

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.FuncOwner
open Silmaril.Wasm.Wax.Full.Decompile

theorem treeAst_eq (t : Silmaril.Wasm.IntType) (e : OpTree) :
    treeAst t e = [Convert.L (.type_ (treeAstTypes t)), treeField t e] := rfl

theorem lowerFields_treeAst_owner (t : Silmaril.Wasm.IntType) (e : OpTree) (st : FieldState)
    (C : FieldCtx)
    (os : OwnerScopes) (hown : C.opts.owners = some os) (hg : C.globalsOnly = false) :
    lowerFields C (treeAst t e) st = (do
      let rt ← recType C.info.remap (treeAstTypes t)
      funcStep (treeField t e) (Convert.ident (Convert.funcName 0))
        (some (Convert.ident (Convert.typeName 0))) (some (treeSign t)) none [e.wax]
        [Convert.stringAttr "export" "run"]
        { st with out := st.out ++ [.types rt], prov := st.prov ++ [.leaf C.run] } C
        (rollingGlobals C.scopeImports C.selection C.allDefined) os.ownerRun) := by
  rw [treeAst_eq]
  simp only [lowerFields, lowerFieldsRec, bind_pure]
  simp only [lowerLocatedRec_treeField_owner t e _ C os hown hg]
  rw [Convert.L, Located.noLoc, lowerLocatedRec, lowerField]
  simp

theorem lowerLocatedRec_treeField_noOwner (t : Silmaril.Wasm.IntType) (e : OpTree)
    (st : FieldState) (C : FieldCtx) (hown : C.opts.owners = none) (hg : C.globalsOnly = false) :
    lowerLocatedRec (treeField t e) st C =
      funcStep (treeField t e) (Convert.ident (Convert.funcName 0))
        (some (Convert.ident (Convert.typeName 0))) (some (treeSign t)) none [e.wax]
        [Convert.stringAttr "export" "run"] st C
        (st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g)))
        (fun _ _ => none) := by
  rw [treeField_eq, lowerLocatedRec]
  exact lowerField_func_noOwner _ _ _ _ _ _ _ _ st C hown hg

theorem lowerFields_treeAst_noOwner (t : Silmaril.Wasm.IntType) (e : OpTree) (st : FieldState)
    (C : FieldCtx) (hown : C.opts.owners = none) (hg : C.globalsOnly = false) :
    lowerFields C (treeAst t e) st = (do
      let rt ← recType C.info.remap (treeAstTypes t)
      funcStep (treeField t e) (Convert.ident (Convert.funcName 0))
        (some (Convert.ident (Convert.typeName 0))) (some (treeSign t)) none [e.wax]
        [Convert.stringAttr "export" "run"]
        { st with out := st.out ++ [.types rt], prov := st.prov ++ [.leaf C.run] } C
        (st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g)))
        (fun _ _ => none)) := by
  rw [treeAst_eq]
  simp only [lowerFields, lowerFieldsRec, bind_pure]
  simp only [lowerLocatedRec_treeField_noOwner t e _ C hown hg]
  rw [Convert.L, Located.noLoc, lowerLocatedRec, lowerField]
  simp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeSecond
