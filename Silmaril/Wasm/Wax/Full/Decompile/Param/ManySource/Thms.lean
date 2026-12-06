module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyPrefix.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.ManyConst.Thms

/-! # Decompile → render → `parseString` for the list template, unconditionally

`ManyPrefix.Thms` composes the proved decompiler, renderer and parser stages with the lexer
obligation `Task.lexManyConstText fs` as a hypothesis. `LexInt.lexManyConstText` proves that
obligation for every `fs`, so these restatements drop it. The source-prefix theorem keeps only
the decompiler's own hypotheses: fewer than `2 ^ 32` functions and distinct export names.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Parse the rendered list back**, up to locations, for every `fs`. -/
theorem parseString_manyConstText (fs : List (String × BitVec 32)) :
    ∃ p, parseString (manyConstText fs) = .ok p ∧ relocModule Loc.dummy p = manyConstAst fs :=
  parseString_manyConstText_of (LexInt.lexManyConstText fs)

/-- The same, with `SameUpToLoc`. -/
theorem parseString_manyConstText_sameUpToLoc (fs : List (String × BitVec 32)) :
    ∃ p, parseString (manyConstText fs) = .ok p ∧ SameUpToLoc p (manyConstAst fs) :=
  parseString_manyConstText_sameUpToLoc_of (LexInt.lexManyConstText fs)

/-- **The production source prefix** (decompile, render, parse) of `manyConstI32 fs`. -/
theorem sourcePrefix_manyConstI32 (fs : List (String × BitVec 32))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) :
    (RoundTrip.sourcePrefix (manyConstI32 fs)).map (relocModule Loc.dummy) =
      .ok (manyConstAst fs) :=
  sourcePrefix_manyConstI32_of fs hlen hnd (LexInt.lexManyConstText fs)

end Silmaril.Wasm.Wax.Full.Decompile.Param
