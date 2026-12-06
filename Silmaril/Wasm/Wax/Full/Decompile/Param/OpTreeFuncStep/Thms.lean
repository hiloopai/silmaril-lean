module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerTreeSecond.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFuncStep

@[expose] public section

/-! # The driver's function step on operator-tree bodies, up to typed lowering

* `funcStep_treeBody`: covers a rotation-free tree body `i` equal to `e.wax` up to locations,
  with `e.depth ≤ 99999`, and the signature `treeSign t`. The driver's `Lower.FuncOwner.funcStep`
  elaborates `i` to `[e.typedAt i 3]` with a **concrete store**: it has `3 + e.leaves` nodes,
  the setup cells 0–2 are roots holding `valtype ⟨vt, none⟩`, and `StoreInv store 3` holds, so
  every tree cell holds that type. Then, **whenever** `lowerFuncWith` on that typed body and
  store returns `field`, and `guardedExportFields` returns `guarded`, the step's output fields
  are exactly `st.out ++ [field] ++ startFields … ++ guarded`. This holds for every
  `FieldCtx`, state, globals and `ownerRun`.
* `lowerLocatedRec_treeField_elab`: the same for the second-pass step on the canonical field
  `treeField t e`, in either owner mode. The store depends on the mode.

**Open:**
* typed lowering itself, meaning success and output of `lowerFuncWith` on `[e.typed 3]`;
* the location and whole-driver bridge, since the `treeField` corollary is for canonical
  locations only;
* `rotl`/`rotr`.

The depth bound is exact for the elaboration entry only. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.FuncOwner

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
            (·.out) = .ok (st.out ++ ([field] ++ startFields n.desc attrs ++ guarded)) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFuncStep.funcStep_treeBody
    f n typ t e i hsh hd attrs st C globals ownerRun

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
            [Convert.stringAttr "export" "run"] ++ guarded)) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFuncStep.lowerLocatedRec_treeField_elab
    t e he hd st C hg

end Silmaril.Wasm.Wax.Full.Decompile.Param
