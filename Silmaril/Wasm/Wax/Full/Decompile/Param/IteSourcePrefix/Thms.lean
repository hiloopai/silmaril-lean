module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourceLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteSourcePrefix

/-! # The shared `if` model's source prefix: decompile, render, parse

For every tree triple, rotations included, with **no premise**:
* production `Convert.decompile (iMod c a b)` returns `iAst c a b` (`decompile_i`, #9510);
* production `Render.render` prints it as `iModText c a b` (`render_iModule`, #9524);
* the production lexer reads that text as `boundModKinds .i32 (iStmtKinds c a b ++ [.semi])`
  (`lex_iModule`, #9524);
* the production parser reads those tokens as a module equal to `iAst c a b` up to locations
  (`parseTokens_i`, #9528), linked by `ast_i`.

So production `parseBytes` on the rendered text's UTF-8, and `parseString` on the text (which is
`parseBytes ∘ toUTF8`), both return that module (`parse_iModText`). `sourcePrefix_ite` holds,
and `roundTrip_sourcePrefix_ite` is the same statement through production
`RoundTrip.sourcePrefix`. This is the counterpart of `EBlock`'s `sourcePrefix_bt`.

Not claimed: elaboration, lowering, `compileWat` or validation. The initial production pipeline
for this model stays all-`i32` and `iNoRot`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

/-- **Parsing the rendered text**, through production `parseBytes` on its UTF-8 and through
`parseString`. -/
theorem parse_iModText (c a b : BTree) :
    ∃ p, parseBytes (iModText c a b).toUTF8 = .ok p ∧ parseString (iModText c a b) = .ok p ∧
      SameUpToLoc p (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteSourcePrefix.parse_iModText c a b

/-- **The source prefix** of the shared `if` model, with no premise. -/
theorem sourcePrefix_ite (c a b : BTree) :
    ∃ str p, Convert.decompile (iMod c a b) = .ok (iAst c a b) ∧
      Render.render (iAst c a b) = .ok str ∧ parseBytes str.toUTF8 = .ok p ∧
      parseString str = .ok p ∧ SameUpToLoc p (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteSourcePrefix.sourcePrefix_ite c a b

/-- **The same through production `RoundTrip.sourcePrefix`.** -/
theorem roundTrip_sourcePrefix_ite (c a b : BTree) :
    ∃ p, RoundTrip.sourcePrefix (iMod c a b) = .ok p ∧ SameUpToLoc p (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteSourcePrefix.roundTrip_sourcePrefix_ite c a b

end Silmaril.Wasm.Wax.Full.Decompile.Param
