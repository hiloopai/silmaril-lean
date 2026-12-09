module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerAt

@[expose] public section

/-! # The lowering driver at any locations; `Task.lowerTree` for operator trees

**The located driver.** `lowerModule_boundModuleAstAt_of` is the conditional driver
`lowerModule_boundModuleAst_of` at the located shell `boundModuleAstAt t ls ws`, for every shell
location `ls` and every body `ws`. It takes the same premises, stated over the located context
`boundFieldCtxAt t ls ws`:
* `hel`: production elaboration, exactly as `funcStep` runs it, at the located signature and the
  function field's location;
* `hcode`: the typed-body lowering result;
* the post-pass conditions `hrefs`, `hls` and `hfun`.

Every driver stage is reproved with `ls` symbolic. `remap_boundFieldCtxAt` shows that the located
context's type-name remapping is the unlocated one, so the lowered module does not depend on
`ls`.

**Operator trees.** For every rotation-free tree `e` of depth at most `99999`:
* `lowerTree_of` discharges the lowering premise `Task.lowerTree t e`. Production
  `Lower.lowerModule` gives `treeLowered t e` on every module `SameUpToLoc` the decompiled AST
  `treeAst t e`, so in particular on the module `parseString` returns. The proof uses:
  * the shell inversion `sameUpToLoc_boundModuleAst_iff` (`BoundModuleReloc`);
  * at the relocated body, the elaboration lane's `elabFuncWith_shaped_typedInt` and
    `OpTree.shaped_of_reloc`;
  * `mapM_typedAt_entry_code` with `noHints_of_reloc`.
* `pipeline_treeMod`: with the merged `LexInt.renderLexTree`, production `RoundTrip.pipeline`
  (decompile, render, parse, lower, resolve, Core projection) returns `treeMod t (e.code t)`
  itself.

**Boundary.**
* The depth bound is real. Production elaboration and lowering both stop at fuel `100000`, so the
  unconditional `∀ e, Task.lowerTree t e` is false.
* Trees with `rotl`/`rotr` are excluded.
* The round trip is structural, through production's own pipeline stages. Nothing here claims
  semantic equivalence. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The located context's lanes are the registered lanes over `boundL t`. -/
theorem lanes_boundFieldCtxAt (t : Silmaril.Wasm.IntType) (ls : BoundLocs)
    (ws : List (Instr Loc)) :
    (boundFieldCtxAt t ls ws).lanes = Lower.lanesWith (boundL t) := rfl

/-- **Production `collectEnv` on the located shell.** -/
theorem collectEnv_boundModuleAstAt (t : Silmaril.Wasm.IntType) (ls : BoundLocs)
    (ws : List (Instr Loc)) :
    Lower.collectEnv (boundModuleAstAt t ls ws) = .ok (boundEnvTypesAt t ls, boundEnvAt t ls) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerAtP.collectEnv_at t ls ws

/-- The located context's type-name remapping is the unlocated one. -/
theorem remap_boundFieldCtxAt (t : Silmaril.Wasm.IntType) (ls : BoundLocs)
    (ws ws' : List (Instr Loc)) :
    (boundFieldCtxAt t ls ws).info.remap = (boundFieldCtx t ws').info.remap :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerAtP.remap_at_eq t ls ws ws'

/-- **The conditional lowering driver at the located shell.** -/
theorem lowerModule_boundModuleAstAt_of (t : Silmaril.Wasm.IntType) (ls : BoundLocs)
    (ws : List (Instr Loc)) (typed : List TypedInstr) (store : Elab.Store)
    (cs : List (List Target.TInstr)) (st : Lower.LState)
    (hel : Elab.run { boundEnvAt t ls with globals := [] }
      (Elab.elabFuncWith (boundFieldCtxAt t ls ws).cfg ((boundSigAt t ls).params.map (·.desc))
        (boundSigAt t ls).results ws ls.fnField none) = .ok (typed, store))
    (hcode : ((typed.mapM (Lower.lowerWith (boundFieldCtxAt t ls ws).lanes)).run
      ⟨store, { (boundFieldCtxAt t ls ws).info with sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none (treeSign t).params) = .ok (cs, st))
    (hrefs : ∀ i ∈ Target.preorderList cs.flatten, Lower.typeRefs i = [])
    (hls : ∀ l ∈ st.allocated.reverse, Lower.valRef l.2 = [])
    (hfun : Lower.refFuncs (Target.preorderList cs.flatten) = []) :
    Lower.lowerModule (boundModuleAstAt t ls ws) =
      .ok { name := none, fields := [boundTypesField t (boundFieldCtxAt t ls ws).info.remap,
        boundFuncOut t (boundFieldCtxAt t ls ws).info.remap st.allocated.reverse cs.flatten] } :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerAtP.lowerModule_boundModuleAstAt_of t ls ws
    typed store cs st hel hcode hrefs hls hfun

/-- **The lowering premise for operator trees**, for every rotation-free tree within the
production fuel. -/
theorem lowerTree_of (t : Silmaril.Wasm.IntType) (e : OpTree) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) : Task.lowerTree t e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerAtP.lowerTree_of t e hr hd

/-- **The production pipeline returns the operator-tree module.** -/
theorem pipeline_treeMod (t : Silmaril.Wasm.IntType) (e : OpTree) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) :
    RoundTrip.pipeline (treeMod t (e.code t)) = .ok (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerAtP.pipeline_treeMod t e hr hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
