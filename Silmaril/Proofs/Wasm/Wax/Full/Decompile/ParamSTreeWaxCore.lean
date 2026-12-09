module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxCore.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeResolve.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxCore

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile

private theorem stages (e : STree) (hl : Task.lowerSTree e) :
    ∃ p, Render.render (boundModuleAst .i32 [e.wax]) = .ok (stModuleText e) ∧
      parseString (stModuleText e) = .ok p ∧
      RoundTrip.compileCore p = .ok (treeMod .i32 (stCode e)) := by
  obtain ⟨p, hr, hp, ha⟩ := parseString_render_stModule e
  have hs : SameUpToLoc p (boundModuleAst .i32 [e.wax]) := by
    rw [← ha]
    exact (sameUpToLoc_relocModule Loc.dummy p).symm
  refine ⟨p, hr, hp, ?_⟩
  rw [compileCore_eq, hl p hs]
  exact resolveToCore_stLowered e

theorem compileCore_stModule_of_lower (e : STree) (hl : Task.lowerSTree e) :
    ∃ p, parseString (stModuleText e) = .ok p ∧
      RoundTrip.compileCore p = .ok (treeMod .i32 (stCode e)) := by
  obtain ⟨p, _, hp, hc⟩ := stages e hl
  exact ⟨p, hp, hc⟩

theorem pipeline_stTree_of_lower (e : STree) (hl : Task.lowerSTree e) :
    RoundTrip.pipeline (treeMod .i32 (stCode e)) = .ok (treeMod .i32 (stCode e)) := by
  obtain ⟨_, hr, hp, hc⟩ := stages e hl
  unfold RoundTrip.pipeline
  rw [RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_stTree_bound e) hr hp]
  exact hc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxCore
