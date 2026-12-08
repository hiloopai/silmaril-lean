module

public import Silmaril.Formats.JsonPointer.Defs
public import Silmaril.Formats.JsonPointer.Tactic
public import Silmaril.Formats.JsonPointer.Thms
public import Silmaril.Formats.JsonPointer.Equiv.Thms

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

/-! ## 5. Scoped literals (`jptr`, `jptr_frag`, `jptr_str` + `*_cert`), `json_pointer_eval`, cache reuse, and custom hooks -/

section ToolingAndExtensionality

open scoped Silmaril.Formats.JsonPointer.Syntax

private def certPlain : ParsedPointer := jptr_cert"/foo/0"
private def certFrag : ParsedUriFragment := jptr_frag_cert"#/c%25d"
private def certStr : ParsedJsonStringPointer := jptr_str_cert"\"/k\\\"l\""

private def sampleOrdered : OrderedJson :=
  .object [
    ("foo", .array [.str "bar", .str "baz"]),
    ("c%d", .number "2"),
    ("k\"l", .number "6"),
    ("nested", .object [("x", .number "10"), ("y", .number "20")])
  ]

-- Kernel-checked `json_pointer_eval` on scoped literals:
example : resolve sampleOrdered jptr"/foo/0" = .ok (.str "bar") := by json_pointer_eval
example : resolve sampleOrdered jptr_frag"#/c%25d" = .ok (.number "2") := by json_pointer_eval
example : resolve sampleOrdered jptr_str"\"/k\\\"l\"" = .ok (.number "6") := by json_pointer_eval

-- Parse-cache reuse via certified literals:
example : resolveStr sampleOrdered certPlain.source = .ok (.str "bar") := by
  rw [certPlain.resolveStr_eq]
  json_pointer_eval [certPlain]

example : resolveUriFragment sampleOrdered certFrag.source = .ok (.number "2") := by
  rw [certFrag.resolveUriFragment_eq]
  json_pointer_eval [certFrag]

example : resolveJsonString sampleOrdered certStr.source = .ok (.number "6") := by
  rw [certStr.resolveJsonString_eq]
  json_pointer_eval [certStr]

-- Prefix evaluation cache reuse:
private theorem cachedNested :
    resolve sampleOrdered jptr"/nested" =
      .ok (.object [("x", .number "10"), ("y", .number "20")]) := by
  json_pointer_eval

example : resolve sampleOrdered (jptr"/nested".append jptr"/y") = .ok (.number "20") := by
  rw [resolve_append_cached cachedNested]
  json_pointer_eval

-- Opt-in custom carrier hook via `@[json_pointer_eval]`:
private inductive CustomNode where
  | leaf (n : Nat)
  | arr (items : Array CustomNode)
  | obj (fields : List (String × CustomNode))
  deriving BEq, Repr

private instance : JsonPointerView CustomNode where
  view
    | .leaf _ => .scalar
    | .arr xs => .array xs
    | .obj fs => .object fs

@[json_pointer_eval] private theorem customNode_view_leaf (n : Nat) :
    JsonPointerView.view (CustomNode.leaf n) = .scalar := rfl
@[json_pointer_eval] private theorem customNode_view_arr (xs : Array CustomNode) :
    JsonPointerView.view (CustomNode.arr xs) = .array xs := rfl
@[json_pointer_eval] private theorem customNode_view_obj (fs : List (String × CustomNode)) :
    JsonPointerView.view (CustomNode.obj fs) = .object fs := rfl

example :
    resolve (CustomNode.obj [("items", .arr #[.leaf 42, .leaf 99])]) jptr"/items/1" =
      .ok (.leaf 99) := by
  json_pointer_eval

-- Syntax round-trip & observational extensionality theorems (`Silmaril.Formats.JsonPointer.Thms`):
example (ptr : JsonPointer) : parse (render ptr) = .ok ptr := parse_render ptr
example (d₁ d₂ : OrderedJson) : OrderedJson.ExtEq d₁ d₂ ↔ PointerObsEq d₁ d₂ :=
  orderedJson_extEq_iff_pointerObsEq d₁ d₂

end ToolingAndExtensionality

/-! ## 6. Observational equivalence, opt-in Setoid/Quotient, and canonical `iff`-equality -/

section EquivAndQuotient

open scoped Silmaril.Formats.JsonPointer.Syntax
open scoped Silmaril.Formats.JsonPointer.ScopedSetoid

private def docAB : OrderedJson := .object [("a", .number "1"), ("b", .number "2")]
private def docBA : OrderedJson := .object [("b", .number "2"), ("a", .number "1")]

example : docAB ≈ docBA := dupFree_keyOrder_counterexample.2

example : PointerQuotient.mk docAB = PointerQuotient.mk docBA :=
  (pointerQuotient_mk_eq_iff docAB docBA).mpr dupFree_keyOrder_counterexample.2

example :
    (PointerQuotient.mk docBA).resolve jptr"/a" =
      .ok (PointerQuotient.mk (.number "1")) := by
  rw [(pointerQuotient_mk_eq_iff docBA docAB).mpr
    (PointerEquiv.equivalence.symm dupFree_keyOrder_counterexample.2)]
  rfl

example (x y : CanonicalOrderedJson) : PointerEquiv x.val y.val ↔ x = y :=
  canonicalOrderedJson_pointerEquiv_iff_eq x y

end EquivAndQuotient

end Silmaril.Formats.JsonPointer.DocExamples
