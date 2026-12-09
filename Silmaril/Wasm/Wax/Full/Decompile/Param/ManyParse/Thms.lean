module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamManyParse

@[expose] public section

/-! # The production parser reads the list template's tokens back, at any locations

For every token array `ts` whose kinds are `manyKinds fs`, production `parseTokens` succeeds,
and its result equals `manyConstAst fs` up to locations. This is the module that decompiling
`manyConstI32 fs` produces (`Many.Thms`). The token locations are arbitrary, so the theorem
composes with any lexer result that has these kinds. The lexer step,
`lex (manyConstText fs).toUTF8`, remains a separate lexer obligation (`ManyPrefix.Defs`).

Fuel is explicit. Each constant function field parses at `moduleField` fuel `k + 9` for every
`k`, with any suffix after it (`moduleField_fieldKinds`). The module theorem runs production
`parseTokens`, whose fuel is `64 × (tokens + 1)`.

No bound on the length of `fs` is needed here, and neither are distinct names: those
assumptions belong to decompilation (`decompile_manyConstI32`), not to parsing.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **One field, explicit fuel**: from token position `j`, with any suffix and any locations,
function `i`'s field tokens parse to `constFnField i (intLit b) name`, up to locations. -/
theorem moduleField_fieldKinds {ts : Array LToken} {j k i : Nat} {name : String}
    {b : BitVec 32} {r : List Token}
    (h : (ts.toList.map (·.tok)).drop j = fieldKinds i name b ++ r) :
    ∃ lf, (Parse.moduleField ts (k + 9)).run j =
        .ok (.plain lf, j + (fieldKinds i name b).length) ∧
      relocLocatedField Loc.dummy lf = constFnField i (Convert.intLit .i32 b) name :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse.moduleField_fieldKinds h

/-- **Token-only parse-back of the list template**: any token array with kinds `manyKinds fs`
parses to `manyConstAst fs`, up to locations. -/
theorem parseTokens_manyKinds {ts : Array LToken} {fs : List (String × BitVec 32)}
    (h : ts.toList.map (·.tok) = manyKinds fs) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = manyConstAst fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse.parseTokens_many h

/-- The same, with `SameUpToLoc`. -/
theorem parseTokens_manyKinds_sameUpToLoc {ts : Array LToken} {fs : List (String × BitVec 32)}
    (h : ts.toList.map (·.tok) = manyKinds fs) :
    ∃ p, parseTokens ts = .ok p ∧ SameUpToLoc p (manyConstAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse.parseTokens_many_sameUpToLoc h

end Silmaril.Wasm.Wax.Full.Decompile.Param
