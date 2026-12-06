module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeFuncStep.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerTreeSecond.Thms

@[expose] public section

/-! # Proofs: the driver's function step on operator-tree bodies

`funcSigOf … (some (treeSign t))` returns `treeSign t` without reading the type table, so
`funcStep` calls `elabFuncWith` on parameters `x_0` and `x_1` (at `Loc.dummy`) and result
`numType (int t)`. `elabFuncWith_shaped` gives the result, and the rest of `funcStep` is
`funcStepLower`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFuncStep

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Lower.FuncOwner

theorem funcStep_treeBody (f : Located (ModuleField Loc)) (n : Ident) (typ : Option Ident)
    (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (globals : List (String × Bool × ValType)) (ownerRun : Loc → Bool → Option Nat) :
    ∃ store, funcStep f n typ (some (treeSign t)) none [i] attrs st C globals ownerRun =
      funcStepLower n typ (some (treeSign t)) none [i] attrs st C ownerRun [e.typedAt i 3]
        store := by
  obtain ⟨store, hrun⟩ := elabFuncWith_shaped C.cfg { st.env with globals } t hsh hd f.loc
    (Convert.ident (Convert.localName 0)) (Convert.ident (Convert.localName 1)) rfl rfl
  refine ⟨store, ?_⟩
  simp only [funcStep, funcSigOf, treeSign, Convert.L, Located.noLoc, List.map_cons,
    List.map_nil, bind, Except.bind, liftDiag, Except.mapError]
  rw [hrun]
  rfl


/-- The operator-tree function field, with owner scopes, after the driver's elaboration. -/
theorem lowerLocatedRec_treeField_owner_elab (t : Silmaril.Wasm.IntType) (e : OpTree)
    (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (st : FieldState) (C : FieldCtx)
    (os : OwnerScopes) (hown : C.opts.owners = some os) (hg : C.globalsOnly = false) :
    ∃ store, lowerLocatedRec (treeField t e) st C =
      funcStepLower (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
        (some (treeSign t)) none [e.wax] [Convert.stringAttr "export" "run"] st C os.ownerRun
        [e.typed 3] store := by
  obtain ⟨store, h⟩ := funcStep_treeBody (treeField t e) (Convert.ident (Convert.funcName 0))
    (some (Convert.ident (Convert.typeName 0))) t (OpTree.shaped_wax e he) hd
    [Convert.stringAttr "export" "run"] st C
    (rollingGlobals C.scopeImports C.selection C.allDefined)
    os.ownerRun
  refine ⟨store, ?_⟩
  rw [lowerLocatedRec_treeField_owner t e st C os hown hg, h, OpTree.typedAt_wax e he]

/-- The same without owner scopes. -/
theorem lowerLocatedRec_treeField_noOwner_elab (t : Silmaril.Wasm.IntType) (e : OpTree)
    (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (st : FieldState) (C : FieldCtx)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false) :
    ∃ store, lowerLocatedRec (treeField t e) st C =
      funcStepLower (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
        (some (treeSign t)) none [e.wax] [Convert.stringAttr "export" "run"] st C
        (fun _ _ => none) [e.typed 3] store := by
  obtain ⟨store, h⟩ := funcStep_treeBody (treeField t e) (Convert.ident (Convert.funcName 0))
    (some (Convert.ident (Convert.typeName 0))) t (OpTree.shaped_wax e he) hd
    [Convert.stringAttr "export" "run"] st C
    (st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g)))
    (fun _ _ => none)
  refine ⟨store, ?_⟩
  rw [lowerLocatedRec_treeField_noOwner t e st C hown hg, h, OpTree.typedAt_wax e he]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFuncStep
