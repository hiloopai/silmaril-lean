module

public import Silmaril.Formats.Sqlite.JsonPath.Parse.Defs

import Silmaril.Proofs.Formats.Sqlite.JsonPath.Parse

public section

namespace Silmaril.Formats.Sqlite.JsonPath.Parse

open Silmaril.Formats Silmaril.Formats.Sqlite.JsonPath

universe u v

@[simp] theorem parsePath_root : parsePath "$" = .ok [] := rfl

@[simp] theorem parsePath_empty : parsePath "" = .error .missingRoot := rfl

/-- Agreement between declared grammar and observed SQLite 3.54.1 interleaved lookup:
for every syntactically valid SQLite JSON path, lazy lookup agrees with strict
parsing followed by `resolveBy` on every JSON document. -/
theorem resolveTextLazyBy_eq_resolveBy_of_parsePath {Key : Type v} {Scalar : Type u} [BEq Key]
    (encodeKey : String → Key) (root : KeyedRawJson Key Scalar) {text : String} {path : Path}
    (h : parsePath text = .ok path) :
    resolveTextLazyBy encodeKey root text = .ok (resolveBy encodeKey root path) :=
  Proofs.Formats.Sqlite.JsonPath.Parse.resolveTextLazyBy_eq_resolveBy_of_parsePath
    encodeKey root h

/-- Specialized agreement theorem over `RawJson Scalar`. -/
theorem resolveTextLazy_eq_resolve_of_parsePath {Scalar : Type u}
    (root : RawJson Scalar) {text : String} {path : Path}
    (h : parsePath text = .ok path) :
    resolveTextLazy root text = .ok (resolve root path) :=
  resolveTextLazyBy_eq_resolveBy_of_parsePath id root h

/-- Observed SQLite 3.54.1 quirk witness #1: `[` checks for `JSONB_ARRAY` before
parsing the bracket body, so `'$[bad]'` on `{}` returns `.ok none` in lazy lookup
despite failing strict grammar parsing. -/
theorem lazy_bracket_on_object_diverges :
    parsePath "$[bad]" = .error (.invalidArrayIndex 2) ∧
    resolveTextLazy (RawJson.mapOf ([] : List (String × RawJson Nat))) "$[bad]" = .ok none := by
  constructor
  · decide
  · simp [resolveTextLazy, resolveTextLazyBy, resolveCharsLazyAux, RawJson.mapOf,
      KeyedRawJson.mapOf]

/-- Observed SQLite 3.54.1 quirk witness #2: a missing object key stops traversal
before parsing the remaining path tail, so `'$.a[bad]'` on `{}` returns `.ok none`
in lazy lookup despite failing strict grammar parsing. -/
theorem lazy_tail_after_missing_key_diverges :
    parsePath "$.a[bad]" = .error (.invalidArrayIndex 4) ∧
    resolveTextLazy (RawJson.mapOf ([] : List (String × RawJson Nat))) "$.a[bad]" = .ok none := by
  constructor
  · decide
  · simp [resolveTextLazy, resolveTextLazyBy, resolveCharsLazyAux, parseDotStep, takeBareLabel,
      resolveStepBy, RawJson.mapOf, KeyedRawJson.mapOf]

/-- Observed SQLite 3.54.1 quirk witness #3: a missing quoted key stops before
rejecting garbage after the closing quote, so `'$."a"x'` on `{"b": 1}` returns
`.ok none` in lazy lookup despite failing strict grammar parsing. -/
theorem lazy_trailing_after_quoted_miss_diverges :
    parsePath "$.\"a\"x" = .error (.unexpectedChar 5 'x') ∧
    resolveTextLazy (RawJson.mapOf [("b", (.scalar 1 : RawJson Nat))]) "$.\"a\"x" = .ok none := by
  constructor
  · decide
  · simp [resolveTextLazy, resolveTextLazyBy, resolveCharsLazyAux, parseDotStep, parseQuotedBody,
      parseQuotedBodyAux, resolveStepBy, RawJson.mapOf, KeyedRawJson.mapOf]

end Silmaril.Formats.Sqlite.JsonPath.Parse
