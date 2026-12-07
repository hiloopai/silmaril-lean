module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeBytes.Thms

@[expose] public section

/-! # Proofs: constant trees from bytes through parse and compile

`pipeline_ctreeMod` (`CTreeRoundTrip`) unfolds into its stages:
* `decompile_ctreeMod`;
* `Render.render`;
* `parseString`;
* `RoundTrip.compileCore`.

The byte entry (`CTreeBytes`) puts `decompileBytes` in place of `decompile`, since both return
`ctreeAst t c`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeBytesCompileP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem stages {t : Silmaril.Wasm.IntType} {c : CTree t} (hd : c.toK.elabDepth ≤ 99998) :
    ∃ s p, Render.render (ctreeAst t c) = .ok s ∧ parseString s = .ok p ∧
      RoundTrip.compileCore p = .ok (treeMod t c.code) := by
  have hp := pipeline_ctreeMod t c hd
  unfold RoundTrip.pipeline RoundTrip.sourcePrefix at hp
  rw [decompile_ctreeMod] at hp
  cases hr : Render.render (ctreeAst t c) with
  | error e => simp [hr, bind, Except.bind, Except.mapError] at hp
  | ok s =>
    cases hq : parseString s with
    | error e => simp [hr, hq, bind, Except.bind, Except.mapError] at hp
    | ok p =>
      simp only [hr, hq, bind, Except.bind, Except.mapError] at hp
      exact ⟨s, p, rfl, hq, hp⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeBytesCompileP
