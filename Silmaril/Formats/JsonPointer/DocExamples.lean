module

public import Silmaril.Formats.JsonPointer.Defs

/-! # Runnable examples for `docs/formats/json/json-pointer.md`

Checked under `lake build --wfail +Silmaril.Formats.JsonPointer.DocExamples`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer.DocExamples

open Silmaril.Formats.JsonPointer

/-! ## 1. Plain RFC 6901 §3 syntax, escaping, and errors -/

example : parse "" = .ok JsonPointer.root := rfl
example : parse "/" = .ok (JsonPointer.ofTokens [""]) := rfl
example : parse "/a~1b/m~0n" = .ok (JsonPointer.ofTokens ["a/b", "m~n"]) := rfl
example : render (JsonPointer.ofTokens ["a/b", "m~n"]) = "/a~1b/m~0n" := rfl

example : parse "foo" = .error (.missingLeadingSlash 'f') := rfl
example : parse "/a~2b" = .error (.invalidEscape 3 '2') := rfl
example : parse "/a~" = .error (.danglingTilde 2) := rfl

/-! ## 2. RFC 6901 §5 JSON string literal and §6 URI fragment representations -/

example : parseJsonStringLiteral "\"/k\\\"l\"" = .ok (JsonPointer.ofTokens ["k\"l"]) := rfl
example : toJsonStringLiteral (JsonPointer.ofTokens ["k\"l"]) = "\"/k\\\"l\"" := rfl

example : parseUriFragment "#" = .ok JsonPointer.root := rfl
example : parseUriFragment "#/c%25d" = .ok (JsonPointer.ofTokens ["c%d"]) := rfl
example : toUriFragment (JsonPointer.ofTokens ["c%d"]) = "#/c%25d" := rfl
example : parseUriFragment "/foo" = .error .missingLeadingHash := rfl

/-! ## 3. Typed resolution on `Lean.Json` vs. duplicate-preserving `OrderedJson` -/

private def sampleLean : Lean.Json :=
  Lean.Json.obj <| Std.TreeMap.Raw.ofList [
    ("foo", Lean.Json.arr #[Lean.Json.str "bar", Lean.Json.str "baz"]),
    ("a/b", Lean.Json.num 1),
    ("k\"l", Lean.Json.num 6)
  ] compare

example : resolveStr sampleLean "/foo/0" = .ok (Lean.Json.str "bar") := rfl
example : resolveUriFragment sampleLean "#/a~1b" = .ok (Lean.Json.num 1) := rfl
example : resolveJsonString sampleLean "\"/k\\\"l\"" = .ok (Lean.Json.num 6) := rfl

-- Array index rules: leading zeros and `"-"` are distinct errors.
example :
    resolveStr sampleLean "/foo/01" =
      .error (.resolve (.invalidArrayIndex 1 "01" .leadingZero)) := rfl
example :
    resolveStr sampleLean "/foo/-" =
      .error (.resolve (.afterLastArrayElement 1)) := rfl

-- Duplicate-preserving `OrderedJson` observes RFC 6901 §4 duplicate-member errors on raw JSON bytes.
private def dupDocBytes : ByteArray :=
  Utf8.encode "{\"k\":1,\"k\":2,\"ok\":3}"

example :
    resolveOrderedJsonBytesWithPointerBytes dupDocBytes (Utf8.encode "/k") =
      .error (.resolve (.duplicateMember 0 "k" 2)) := rfl

example :
    resolveOrderedJsonBytesWithPointerBytes dupDocBytes (Utf8.encode "/ok") =
      .ok (.number "3") := rfl

/-! ## 4. UTF-8 pointer and document byte APIs -/

private def utf8DocBytes : ByteArray :=
  Utf8.encode "{\"foo\":[\"bar\",\"baz\"],\"c%d\":2}"

example :
    resolveOrderedJsonBytesWithUriFragmentBytes utf8DocBytes (Utf8.encode "#/c%25d") =
      .ok (.number "2") := rfl

example :
    resolveOrderedJsonBytesWithJsonStringBytes utf8DocBytes (Utf8.encode "\"/foo/1\"") =
      .ok (.str "baz") := rfl

end Silmaril.Formats.JsonPointer.DocExamples
