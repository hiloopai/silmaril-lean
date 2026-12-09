module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.CTreeModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms

@[expose] public section

/-! # Proofs: the production pipeline on the constant-tree family, from its two open premises

The source prefix is decompile (`decompile_ctreeMod`), then render and lex (`renderLex_ctree`),
then `parseTokens` (the premise `Task.parseCTree`). `parseString` is `lex` followed by
`parseTokens`, so these stages compose through `RoundTrip.sourcePrefix_of_stages`. The compile
side is lowering (the premise `Task.lowerCTree`), then `resolveToCore_ctreeLowered`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreePipeline

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem sourcePrefix_of (t : Silmaril.Wasm.IntType) (c : CTree t) (hP : Task.parseCTree t c) :
    ∃ p, RoundTrip.sourcePrefix (treeMod t c.code) = .ok p ∧ SameUpToLoc p (ctreeAst t c) := by
  obtain ⟨s, ts, hr, hl, hk⟩ := LexInt.renderLex_ctree t c
  obtain ⟨p, hp, hsame⟩ := hP ts hk
  have hs : parseString s = .ok p := by simp only [parseString, parseBytes, hl, hp]
  exact ⟨p, RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_ctreeMod t c) hr hs, hsame⟩

theorem pipeline_of (t : Silmaril.Wasm.IntType) (c : CTree t) (hP : Task.parseCTree t c)
    (hL : Task.lowerCTree t c) :
    RoundTrip.pipeline (treeMod t c.code) = .ok (treeMod t c.code) := by
  obtain ⟨p, hs, hsame⟩ := sourcePrefix_of t c hP
  unfold RoundTrip.pipeline
  rw [hs]
  show RoundTrip.compileCore p = _
  rw [compileCore_eq, hL p hsame]
  exact resolveToCore_ctreeLowered t c

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreePipeline
