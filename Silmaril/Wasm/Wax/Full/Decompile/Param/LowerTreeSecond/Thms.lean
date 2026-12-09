module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerTreeSecond.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeSecond

@[expose] public section

/-! # The second field pass on the operator-tree template, in both owner modes

For every tree `e` and width `t`, production `Lower.lowerFields C (treeAst t e) st` with
`C.globalsOnly = false` is the type field's `recType C.info.remap (treeAstTypes t)`, which is left
symbolic, followed by `Lower.FuncOwner.funcStep` on the function field. Function elaboration
(`Elab.run`) is symbolic, and there is no owner replay:

* `lowerFields_treeAst_owner`: with owner scopes. The body is elaborated in
  `rollingGlobals C.scopeImports C.selection C.allDefined`, and the provenance piece carries
  `stmtNodes os.ownerRun []`;
* `lowerFields_treeAst_noOwner`: without owner scopes. The body is elaborated in
  `st.env.globals` followed by the later `C.allGlobals`, and the provenance piece carries
  `stmtNodes (fun _ _ => none) []`.

The two modes differ only in those two inputs, for the same `FieldCtx`; see
`Lower.FuncOwner.lowerField_func_owner_dropProv`. Nothing here claims that `recType`,
elaboration or lowering succeeds, or describes how `lowerModuleAll` builds `C` in each mode. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Lower Lower.FuncOwner

theorem treeAst_eq (t : Silmaril.Wasm.IntType) (e : OpTree) :
    treeAst t e = [Convert.L (.type_ (treeAstTypes t)), treeField t e] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeSecond.treeAst_eq
    t e

theorem lowerFields_treeAst_owner (t : Silmaril.Wasm.IntType) (e : OpTree) (st : FieldState)
    (C : FieldCtx)
    (os : OwnerScopes) (hown : C.opts.owners = some os) (hg : C.globalsOnly = false) :
    lowerFields C (treeAst t e) st = (do
      let rt ← recType C.info.remap (treeAstTypes t)
      funcStep (treeField t e) (Convert.ident (Convert.funcName 0))
        (some (Convert.ident (Convert.typeName 0))) (some (treeSign t)) none [e.wax]
        [Convert.stringAttr "export" "run"]
        { st with out := st.out ++ [.types rt], prov := st.prov ++ [.leaf C.run] } C
        (rollingGlobals C.scopeImports C.selection C.allDefined) os.ownerRun) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeSecond.lowerFields_treeAst_owner
    t e st C os hown hg

theorem lowerLocatedRec_treeField_noOwner (t : Silmaril.Wasm.IntType) (e : OpTree)
    (st : FieldState) (C : FieldCtx) (hown : C.opts.owners = none) (hg : C.globalsOnly = false) :
    lowerLocatedRec (treeField t e) st C =
      funcStep (treeField t e) (Convert.ident (Convert.funcName 0))
        (some (Convert.ident (Convert.typeName 0))) (some (treeSign t)) none [e.wax]
        [Convert.stringAttr "export" "run"] st C
        (st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g)))
        (fun _ _ => none) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeSecond.lowerLocatedRec_treeField_noOwner
    t e st C hown hg

theorem lowerFields_treeAst_noOwner (t : Silmaril.Wasm.IntType) (e : OpTree) (st : FieldState)
    (C : FieldCtx) (hown : C.opts.owners = none) (hg : C.globalsOnly = false) :
    lowerFields C (treeAst t e) st = (do
      let rt ← recType C.info.remap (treeAstTypes t)
      funcStep (treeField t e) (Convert.ident (Convert.funcName 0))
        (some (Convert.ident (Convert.typeName 0))) (some (treeSign t)) none [e.wax]
        [Convert.stringAttr "export" "run"]
        { st with out := st.out ++ [.types rt], prov := st.prov ++ [.leaf C.run] } C
        (st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g)))
        (fun _ _ => none)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeSecond.lowerFields_treeAst_noOwner
    t e st C hown hg

end Silmaril.Wasm.Wax.Full.Decompile.Param
