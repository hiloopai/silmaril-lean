module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerCompose.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTreeLowerCompose

@[expose] public section

/-! # The operator-tree instance of the conditional lowering driver

This composes the merged typed-body lowering theorem `mapM_typedAt_entry_code` (`OpTreeCode`)
into the conditional driver (`BoundLowerCompose`). The driver's body-lowering premise `hcode`,
its code postcondition and its allocation postcondition are all discharged for operator trees.
What remains is elaboration-side:

* `hel`: production elaboration, exactly as `FuncOwner.funcStep` runs it on the tree's AST,
  returns the typed body `[e.typedAt i c]` and a store;
* `hty`: `OpTree.TypedInt` for that store and the driver's `TypeInfo` with `sideRemap` cleared;
* `hd`: the tree's depth is below production `Lower.dispatchFuel`;
* `hs`, `hh`: the source instruction is shaped like the tree and carries no hints.

`lowerModule_treeAst_of` concludes that production `Lower.lowerModule (treeAst t e)` is exactly
the operator-tree lane's lowered target `treeLowered t e`.

At the decompiler's own tree `i = e.wax`, the source premises hold for trees without rotations
(`noHints_wax`, with `OpTree.shaped_wax`). `lowerModule_treeAst_wax_of` and
`compileCore_treeAst_of` state the result with only `hel`, `hty` and `hd` left. The second adds
production resolution and Core projection (`resolveToCore_treeLowered`): `RoundTrip.compileCore`
of the tree's AST returns `treeMod t (e.code t)`.

**Within the rotation-free, depth-bounded profile at the canonical AST's locations.**
`lowerModule_treeAst` and `compileCore_treeAst` discharge `hel`, `hty` and `hd` for every
rotation-free tree of depth at most `99999`, for the canonical AST `treeAst t e` itself. They use the
elaboration lane's `elabFuncWith_shaped_typedInt` (`OpTreeElabTypedEntry`) at `funcStep`'s
exact configuration, environment, location, parameter names and `TypeInfo` (with `sideRemap`
cleared), with `c = 3`. Its lowering half is `mapM_typedAt_entry_code` (`OpTreeCode`), through
`lowerModule_treeAst_wax_of`.

**Boundary.**
* In the `_of` forms, `hel`, `hty` and `hd` are premises. The unconditional forms take them from
  the elaboration lane's theorems, which are reused and not restated.
* The conclusions are about the canonical AST at its own locations. There is no `SameUpToLoc`
  quantifier, so they are not location-uniform, and they are not text or byte theorems. The
  location-uniform `Task.lowerTree` is `BoundLowerAt.lowerTree_of`.
* Trees with `rotl`/`rotr` are excluded from the `e.wax` forms, which use `OpTree.NoRot`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

/-- **The operator-tree instance of the driver**, conditional on the elaboration witness and its
typing. -/
theorem lowerModule_treeAst_of (t : Silmaril.Wasm.IntType) (e : OpTree) (i : Instr Loc)
    (c : Nat) (store : Elab.Store)
    (hel : Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t [e.wax]).cfg ((treeSign t).params.map (·.desc))
        (treeSign t).results [e.wax] Loc.dummy none) = .ok ([e.typedAt i c], store))
    (hd : e.depth < Lower.dispatchFuel) (hs : e.Shaped i)
    (hty : e.TypedInt ⟨store, { (boundFieldCtx t [e.wax]).info with
      sideRemap := fun _ _ => none }⟩ t i c)
    (hh : e.NoHints i) :
    Lower.lowerModule (treeAst t e) = .ok (treeLowered t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeP.lowerModule_treeAst_of
    t e i c store hel hd hs hty hh

/-- The decompiler's tree carries no hints. -/
theorem noHints_wax (e : OpTree) (hr : e.NoRot) : e.NoHints e.wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeP.noHints_wax e hr

/-- **At the decompiler's own tree**, only `hel`, `hty` and `hd` remain. -/
theorem lowerModule_treeAst_wax_of (t : Silmaril.Wasm.IntType) (e : OpTree) (c : Nat)
    (store : Elab.Store) (hr : e.NoRot)
    (hel : Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t [e.wax]).cfg ((treeSign t).params.map (·.desc))
        (treeSign t).results [e.wax] Loc.dummy none) = .ok ([e.typedAt e.wax c], store))
    (hd : e.depth < Lower.dispatchFuel)
    (hty : e.TypedInt ⟨store, { (boundFieldCtx t [e.wax]).info with
      sideRemap := fun _ _ => none }⟩ t e.wax c) :
    Lower.lowerModule (treeAst t e) = .ok (treeLowered t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeP.lowerModule_treeAst_wax_of
    t e c store hr hel hd hty

/-- **Lower, resolve and project** the tree's AST, under the same premises. -/
theorem compileCore_treeAst_of (t : Silmaril.Wasm.IntType) (e : OpTree) (c : Nat)
    (store : Elab.Store) (hr : e.NoRot)
    (hel : Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t [e.wax]).cfg ((treeSign t).params.map (·.desc))
        (treeSign t).results [e.wax] Loc.dummy none) = .ok ([e.typedAt e.wax c], store))
    (hd : e.depth < Lower.dispatchFuel)
    (hty : e.TypedInt ⟨store, { (boundFieldCtx t [e.wax]).info with
      sideRemap := fun _ _ => none }⟩ t e.wax c) :
    RoundTrip.compileCore (treeAst t e) = .ok (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeP.compileCore_treeAst_of
    t e c store hr hel hd hty

/-- **Production lowering of the canonical tree AST**, within the rotation-free, depth-bounded
profile at the canonical AST's locations. -/
theorem lowerModule_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) :
    Lower.lowerModule (treeAst t e) = .ok (treeLowered t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeP.lowerModule_treeAst t e hr hd

/-- **Lower, resolve and project** the canonical tree AST, within the rotation-free,
depth-bounded profile at the canonical AST's locations. -/
theorem compileCore_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) :
    RoundTrip.compileCore (treeAst t e) = .ok (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeP.compileCore_treeAst t e hr hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
