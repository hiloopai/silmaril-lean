module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms

@[expose] public section

/-! # Proofs: the production pipeline on the operator-tree family, from its two open premises -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreePipeline

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem pipeline_of (t : Silmaril.Wasm.IntType) (e : OpTree) (hT : Task.renderLexTree t e)
    (hL : Task.lowerTree t e) :
    RoundTrip.pipeline (treeMod t (e.code t)) = .ok (treeMod t (e.code t)) := by
  have hs := sourcePrefix_treeMod_of t e hT
  cases h : RoundTrip.sourcePrefix (treeMod t (e.code t)) with
  | error err => rw [h] at hs; cases hs
  | ok p =>
    rw [h] at hs
    have hr : relocModule Loc.dummy p = treeAst t e := by simpa [Except.map] using hs
    have hsame : SameUpToLoc p (treeAst t e) :=
      (sameUpToLoc_iff Loc.dummy).mpr (by rw [hr, ← hr, relocModule_relocModule])
    unfold RoundTrip.pipeline
    rw [h]
    show RoundTrip.compileCore p = _
    rw [compileCore_eq, hL p hsame]
    exact resolveToCore_treeLowered t e

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreePipeline
