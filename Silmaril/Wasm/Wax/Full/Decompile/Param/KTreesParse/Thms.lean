module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLex.Thms
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesParse

/-! # Production parse of every module in the generated `ktreesAst` profile

These hold for **every** list `fs` of (export name, function) pairs in the generated `ktreesAst`
profile of #8720 (constant-tree functions with direct calls), with no hypotheses. Token
locations are arbitrary.

* `moduleField_kfieldKinds`: production `Parse.moduleField` reads the tokens of one function
  field, `kfieldKinds j f name` (`KTreesLex.Defs`), as `ktreeFnField j f name` up to locations.
  This holds at any function index `j`, either width, any `KTree` body and any export name,
  from any cursor and before any suffix. The fuel is `k + 16 * ksize + 21` for every `k`.
* `parseTokens_ktreesKinds`: production `parseTokens` reads every token array of kinds
  `ktreesKinds fs` as `ktreesAst fs`, up to locations: both type lines, then every field in
  index order. Its own fuel, `64 * (tokens + 1)`, covers every body, because each tree's tokens
  are part of the input.
* `parseString_ktreesText` and `parseString_render_ktreesAst`: the public endpoints. Production
  `Render.render` prints `ktreesAst fs` (#9136), and production `parseString` (UTF-8 `lex`, #9144,
  then `parseTokens`) reads that text back as `ktreesAst fs`, `SameUpToLoc`.
* `parseBytes_ktreesText`: the same at the byte entry point, production `parseBytes` of the
  text's UTF-8 bytes. `parseString s` is `parseBytes s.toUTF8` by definition, so this is the same
  path, stated on bytes.
* `decompile_render_parse_ktreesMod`: production `Convert.decompile` of the Wasm module
  `ktreesMod fs` gives an AST `a`, production `Render.render a` gives WAX text `txt`, and
  production `parseBytes txt.toUTF8` reads it back as `a`, `SameUpToLoc`. The hypotheses are
  exactly `decompile_ktreesMod`'s: fewer than `2 ^ 32` functions, distinct export names, and
  `callsOk`. This is the representation endpoint only: decompile, render and parse.

**Export names are exact bytes.** The parser keeps an export value as the string literal's
bytes, and `ktreesAst` holds `Convert.stringAttr`'s `name.toUTF8.toList`. The read-back compares
those bytes. Nothing here converts bytes back to a `String` (`String.fromUTF8?` and
`Lower.exportName`), so no name condition arises.

**How.** The body is #9118's `KTreeExprParse` precedence proof, at statement level. The field
header reuses `BoundBodyParse`'s two-parameter field and `OpTreeModuleParse`'s type line and
`funDecl`. Those lemmas now take the export bytes, function name and type name as parameters,
and their earlier `run` / `f_0` / `t_0` statements are instances.

**Not covered.** Lowering or elaboration of the parsed module back to Wasm, name resolution,
validation of the result, and Wasm binary APIs. No production parser, lexer or renderer is
changed. `KTrees.Defs` is used read-only.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

/-- **One function field**, at any index, width, tree and export name. -/
theorem moduleField_kfieldKinds {ts : Array LToken} {i k j : Nat} {name : String}
    {t : Silmaril.Wasm.IntType} {c : KTree t} {r : List Token}
    (h : (ts.toList.map (·.tok)).drop i = kfieldKinds j ⟨t, c⟩ name ++ r) :
    ∃ lf, (Parse.moduleField ts (k + 16 * c.ksize + 21)).run i =
        .ok (.plain lf, i + (kfieldKinds j ⟨t, c⟩ name).length) ∧
      relocLocatedField Loc.dummy lf = ktreeFnField j ⟨t, c⟩ name :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesParse.frun_moduleField_kfn h

/-- **The module, from tokens**, up to locations. -/
theorem parseTokens_ktreesKinds {ts : Array LToken} {fs : List (String × KFn)}
    (h : ts.toList.map (·.tok) = ktreesKinds fs) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = ktreesAst fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesParse.parseTokens_ktrees h

/-- The same, with `SameUpToLoc`. -/
theorem parseTokens_ktreesKinds_sameUpToLoc {ts : Array LToken} {fs : List (String × KFn)}
    (h : ts.toList.map (·.tok) = ktreesKinds fs) :
    ∃ p, parseTokens ts = .ok p ∧ SameUpToLoc p (ktreesAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesParse.parseTokens_ktrees_sameUpToLoc h

/-- **Lex and parse the module text.** -/
theorem parseString_ktreesText (fs : List (String × KFn)) :
    ∃ p, parseString (ktreesText fs) = .ok p ∧ SameUpToLoc p (ktreesAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesParse.parseString_ktreesText fs

/-- **Render, then parse**, through the production endpoints. -/
theorem parseString_render_ktreesAst (fs : List (String × KFn)) :
    ∃ txt p, Render.render (ktreesAst fs) = .ok txt ∧ parseString txt = .ok p ∧
      SameUpToLoc p (ktreesAst fs) :=
  ⟨_, _, render_ktreesAst fs, (parseString_ktreesText fs).choose_spec⟩

/-- **The byte entry point**: production `parseBytes` of the text's UTF-8 bytes. -/
theorem parseBytes_ktreesText (fs : List (String × KFn)) :
    ∃ p, parseBytes (ktreesText fs).toUTF8 = .ok p ∧ SameUpToLoc p (ktreesAst fs) :=
  parseString_ktreesText fs

/-- **Decompile, render, then parse the bytes**, under `decompile_ktreesMod`'s hypotheses. -/
theorem decompile_render_parse_ktreesMod (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    ∃ a txt p, Convert.decompile (ktreesMod fs) = .ok a ∧ Render.render a = .ok txt ∧
      parseBytes txt.toUTF8 = .ok p ∧ SameUpToLoc p a :=
  ⟨_, _, _, decompile_ktreesMod fs hlen hnd hcalls, render_ktreesAst fs,
    (parseBytes_ktreesText fs).choose_spec⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
