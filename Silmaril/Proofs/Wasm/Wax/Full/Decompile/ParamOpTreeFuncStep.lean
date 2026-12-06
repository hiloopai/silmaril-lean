module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerTreeSecond.Thms

@[expose] public section

/-! # Proofs: the driver's function step on operator-tree bodies

`funcSigOf … (some (treeSign t))` returns `treeSign t` without reading the type table, so
`funcStep` calls `elabFuncWith` on parameters `x_0` and `x_1` (at `Loc.dummy`) and result
`numType (int t)`. `elabFuncWith_shaped` gives the result and the store facts. Given the typed
lowering's and the export guard's results, the rest of `funcStep` reduces by unfolding. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFuncStep

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Lower.FuncOwner

/-- The driver's function step on a shaped tree body: the elaboration it performs returns
`[e.typedAt i 3]` with a store satisfying the elaboration invariant, and whenever the typed
lowering and the export guard succeed, the step emits exactly their fields. -/
theorem funcStep_treeBody (f : Located (ModuleField Loc)) (n : Ident) (typ : Option Ident)
    (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (globals : List (String × Bool × ValType)) (ownerRun : Loc → Bool → Option Nat) :
    ∃ store : Store,
      store.nodes.size = 3 + e.leaves ∧ StoreInv store 3 ⟨Convert.numType (.int t), none⟩ ∧
      (∀ j, j < 3 →
        store.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩))) ∧
      ∀ field guarded,
        lowerFuncWith C.lanes ⟨store, { C.info with sideRemap := fun _ _ => none }⟩ n typ
          (some (treeSign t)) [e.typedAt i 3] attrs none = .ok field →
        guardedExportFields .func n.desc attrs = .ok guarded →
        (funcStep f n typ (some (treeSign t)) none [i] attrs st C globals ownerRun).map
            (·.out) = .ok (st.out ++ ([field] ++ startFields n.desc attrs ++ guarded)) := by
  obtain ⟨store, hrun, hsz, hinv, hroots⟩ := elabFuncWith_shaped C.cfg { st.env with globals } t
    hsh hd f.loc (Convert.ident (Convert.localName 0)) (Convert.ident (Convert.localName 1)) rfl rfl
  refine ⟨store, hsz, hinv, hroots, fun field guarded hlow hg => ?_⟩
  simp only [funcStep, funcSigOf, treeSign, Convert.L, Located.noLoc, List.map_cons,
    List.map_nil, bind, Except.bind, liftDiag, Except.mapError]
  rw [hrun]
  simp only [treeSign, Convert.L, Located.noLoc] at hlow
  simp only [hlow, hg, pure, Except.pure, Except.map]


/-- The canonical function field `treeField t e`, second pass, either owner mode: the same
store interface and emitted fields, at canonical locations (`e.wax`, `e.typed`). -/
theorem lowerLocatedRec_treeField_elab (t : Silmaril.Wasm.IntType) (e : OpTree)
    (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (st : FieldState) (C : FieldCtx)
    (hg : C.globalsOnly = false) :
    ∃ store : Store,
      store.nodes.size = 3 + e.leaves ∧ StoreInv store 3 ⟨Convert.numType (.int t), none⟩ ∧
      (∀ j, j < 3 →
        store.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩))) ∧
      ∀ field guarded,
        lowerFuncWith C.lanes ⟨store, { C.info with sideRemap := fun _ _ => none }⟩
          (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
          (some (treeSign t)) [e.typed 3] [Convert.stringAttr "export" "run"] none = .ok field →
        guardedExportFields .func (Convert.ident (Convert.funcName 0)).desc
          [Convert.stringAttr "export" "run"] = .ok guarded →
        (lowerLocatedRec (treeField t e) st C).map (·.out) =
          .ok (st.out ++ ([field] ++ startFields (Convert.ident (Convert.funcName 0)).desc
            [Convert.stringAttr "export" "run"] ++ guarded)) := by
  cases hown : C.opts.owners with
  | some os =>
    obtain ⟨store, h1, h2, h3, h4⟩ := funcStep_treeBody (treeField t e)
      (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0))) t
      (OpTree.shaped_wax e he) hd [Convert.stringAttr "export" "run"] st C
      (rollingGlobals C.scopeImports C.selection C.allDefined) os.ownerRun
    refine ⟨store, h1, h2, h3, fun field guarded hlow hgd => ?_⟩
    rw [lowerLocatedRec_treeField_owner t e st C os hown hg]
    exact h4 field guarded (by rw [OpTree.typedAt_wax e he]; exact hlow) hgd
  | none =>
    obtain ⟨store, h1, h2, h3, h4⟩ := funcStep_treeBody (treeField t e)
      (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0))) t
      (OpTree.shaped_wax e he) hd [Convert.stringAttr "export" "run"] st C
      (st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g)))
      (fun _ _ => none)
    refine ⟨store, h1, h2, h3, fun field guarded hlow hgd => ?_⟩
    rw [lowerLocatedRec_treeField_noOwner t e st C hown hg]
    exact h4 field guarded (by rw [OpTree.typedAt_wax e he]; exact hlow) hgd

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFuncStep
