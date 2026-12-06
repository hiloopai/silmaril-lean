module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeFuncStep.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerTreeSecond.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFuncStep

@[expose] public section

/-! # The driver's function step on operator-tree bodies, after elaboration

* `funcStep_treeBody`: for a rotation-free tree body `i` equal to `e.wax` up to locations,
  with `e.depth ≤ 99999`, and the signature `treeSign t`, the driver's
  `Lower.FuncOwner.funcStep` equals `funcStepLower` on `[e.typedAt i 3]` for some store. This
  holds for every `FieldCtx`, state, globals and `ownerRun`.
* `lowerLocatedRec_treeField_owner_elab` and `lowerLocatedRec_treeField_noOwner_elab`: so the
  second-pass `lowerLocatedRec` on the actual function field `treeField t e`, in either owner
  mode, is `funcStepLower` on `[e.typed 3]`.

**What remains** is exactly the typed lowering: `lowerFuncWith` on `[e.typed 3]` (or
`[e.typedAt i 3]`) with the resulting store, then the export and start fields. Nothing here
claims that lowering succeeds or what it produces. The scope stays rotation-free and
depth-bounded. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.FuncOwner

theorem funcStep_treeBody (f : Located (ModuleField Loc)) (n : Ident) (typ : Option Ident)
    (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (globals : List (String × Bool × ValType)) (ownerRun : Loc → Bool → Option Nat) :
    ∃ store, funcStep f n typ (some (treeSign t)) none [i] attrs st C globals ownerRun =
      funcStepLower n typ (some (treeSign t)) none [i] attrs st C ownerRun [e.typedAt i 3]
        store :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFuncStep.funcStep_treeBody
    f n typ t e i hsh hd attrs st C globals ownerRun

/-- The operator-tree function field, with owner scopes, after the driver's elaboration. -/
theorem lowerLocatedRec_treeField_owner_elab (t : Silmaril.Wasm.IntType) (e : OpTree)
    (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (st : FieldState) (C : FieldCtx)
    (os : OwnerScopes) (hown : C.opts.owners = some os) (hg : C.globalsOnly = false) :
    ∃ store, lowerLocatedRec (treeField t e) st C =
      funcStepLower (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
        (some (treeSign t)) none [e.wax] [Convert.stringAttr "export" "run"] st C os.ownerRun
        [e.typed 3] store :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFuncStep.lowerLocatedRec_treeField_owner_elab
    t e he hd st C os hown hg

/-- The same without owner scopes. -/
theorem lowerLocatedRec_treeField_noOwner_elab (t : Silmaril.Wasm.IntType) (e : OpTree)
    (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (st : FieldState) (C : FieldCtx)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false) :
    ∃ store, lowerLocatedRec (treeField t e) st C =
      funcStepLower (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
        (some (treeSign t)) none [e.wax] [Convert.stringAttr "export" "run"] st C
        (fun _ _ => none) [e.typed 3] store :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFuncStep.lowerLocatedRec_treeField_noOwner_elab
    t e he hd st C hown hg

end Silmaril.Wasm.Wax.Full.Decompile.Param
