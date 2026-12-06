module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyPrefix.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamManyPrefix

@[expose] public section

/-! # Decompile → render → `parseString` for the list template, given the lexer obligation

These theorems compose the proved stages:

* `decompile_manyConstI32`, which assumes fewer than `2 ^ 32` functions and distinct export names;
* `render_manyConstI32`, which assumes nothing;
* `parseTokens_manyKinds`, which assumes nothing beyond the token kinds;

with the lexer stage `Task.lexManyConstText fs`, taken as a hypothesis. Each assumption is attached
only to the stage that needs it: the `parseString` theorem takes the lexer obligation alone, and
the source-prefix theorem adds the decompiler's two hypotheses. The lexer lane proves the
obligation (`LexInt.lexManyConstText`); `ManySource.Thms` gives the unconditional versions.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Parse the rendered list back**, given the lexer obligation, up to locations. -/
theorem parseString_manyConstText_of {fs : List (String × BitVec 32)}
    (hlex : Task.lexManyConstText fs) :
    ∃ p, parseString (manyConstText fs) = .ok p ∧ relocModule Loc.dummy p = manyConstAst fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ManyPrefix.parseString_of hlex

/-- The same, with `SameUpToLoc`. -/
theorem parseString_manyConstText_sameUpToLoc_of {fs : List (String × BitVec 32)}
    (hlex : Task.lexManyConstText fs) :
    ∃ p, parseString (manyConstText fs) = .ok p ∧ SameUpToLoc p (manyConstAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ManyPrefix.parseString_sameUpToLoc_of hlex

/-- **The production source prefix** (decompile, render, parse) of `manyConstI32 fs`, given the
lexer obligation. The size and distinct-name hypotheses are the decompiler's. -/
theorem sourcePrefix_manyConstI32_of (fs : List (String × BitVec 32))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup)
    (hlex : Task.lexManyConstText fs) :
    (RoundTrip.sourcePrefix (manyConstI32 fs)).map (relocModule Loc.dummy) =
      .ok (manyConstAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ManyPrefix.sourcePrefix_of fs hlen hnd hlex

end Silmaril.Wasm.Wax.Full.Decompile.Param
