module

public import Silmaril.Formats.JsonPointer.Tactic

/-!
# Examples for JSON Pointer literals, `json_pointer_eval`, and opt-in / cache seams

Kernel-checked examples exercising:
* Scoped compile-time literals (`jptr"..."`, `jptr_cert"..."`, `jptr_frag"..."`,
  `jptr_frag_cert"..."`, `jptr_str"..."`, `jptr_str_cert"..."`),
* Kernel-checked `json_pointer_eval` on `OrderedJson` and `Lean.Json`,
* Parse-cache reuse (`ParsedPointer.resolveStr_eq`, `ParsedUriFragment.resolveUriFragment_eq`,
  `ParsedJsonStringPointer.resolveJsonString_eq`),
* Prefix-evaluation cache reuse (`resolve_append_cached`, `resolve_append_error_cached`,
  `resolve_push_cached`),
* Opt-in downstream carrier extension via `@[json_pointer_eval]`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer.SyntaxExamples

open scoped Silmaril.Formats.JsonPointer.Syntax

/-! ## Scoped compile-time JSON Pointer literals -/

example : jptr"" = JsonPointer.root := rfl
example : jptr"/" = JsonPointer.ofTokens [""] := rfl
example : jptr"/a~1b/m~0n" = JsonPointer.ofTokens ["a/b", "m~n"] := rfl
example : jptr"/~01/~10" = JsonPointer.ofTokens ["~1", "/0"] := rfl

def certPlain : ParsedPointer := jptr_cert"/foo/0"
def certPlainExpected : ParsedPointer := jptr"/a~1b"

example : certPlain.pointer = JsonPointer.ofTokens ["foo", "0"] := rfl
example : certPlainExpected.pointer = JsonPointer.ofTokens ["a/b"] := rfl

example : jptr_frag"#" = JsonPointer.root := rfl
example : jptr_frag"#/c%25d" = JsonPointer.ofTokens ["c%d"] := rfl
example : jptr_frag"#/a~1b" = JsonPointer.ofTokens ["a/b"] := rfl

def certFrag : ParsedUriFragment := jptr_frag_cert"#/c%25d"
example : certFrag.pointer = JsonPointer.ofTokens ["c%d"] := rfl

example : jptr_str"\"\"" = JsonPointer.root := rfl
example : jptr_str"\"/k\\\"l\"" = JsonPointer.ofTokens ["k\"l"] := rfl
example : jptr_str"\"/\\u007e1\"" = JsonPointer.ofTokens ["/"] := rfl

def certStr : ParsedJsonStringPointer := jptr_str_cert"\"/k\\\"l\""
example : certStr.pointer = JsonPointer.ofTokens ["k\"l"] := rfl

/-! ## Kernel-checked `json_pointer_eval` on `OrderedJson` and `Lean.Json` -/

def sampleOrdered : OrderedJson :=
  .object [
    ("foo", .array [.str "bar", .str "baz"]),
    ("a/b", .number "1"),
    ("c%d", .number "2"),
    ("k\"l", .number "6"),
    ("nested", .object [("x", .number "10"), ("y", .number "20")])
  ]

example : resolve sampleOrdered jptr"/foo/0" = .ok (.str "bar") := by
  json_pointer_eval

example : resolve sampleOrdered jptr"/a~1b" = .ok (.number "1") := by
  json_pointer_eval

example : resolve sampleOrdered jptr_frag"#/c%25d" = .ok (.number "2") := by
  json_pointer_eval

example : resolve sampleOrdered jptr_str"\"/k\\\"l\"" = .ok (.number "6") := by
  json_pointer_eval

example : resolve sampleOrdered jptr"/foo/-" = .error (.afterLastArrayElement 1) := by
  json_pointer_eval

def sampleLean : Lean.Json :=
  Lean.Json.obj <| Std.TreeMap.Raw.ofList [
    ("foo", Lean.Json.arr #[Lean.Json.str "bar", Lean.Json.str "baz"]),
    ("a/b", Lean.Json.num 1)
  ] compare

example : resolve sampleLean jptr"/foo/1" = .ok (Lean.Json.str "baz") := by
  json_pointer_eval

example : resolve sampleLean jptr"/a~1b" = .ok (Lean.Json.num 1) := by
  json_pointer_eval

/-! ## Parse-cache reuse via certified literals -/

example : resolveStr sampleOrdered certPlain.source = .ok (.str "bar") := by
  rw [certPlain.resolveStr_eq]
  json_pointer_eval [certPlain]

example : resolveUriFragment sampleOrdered certFrag.source = .ok (.number "2") := by
  rw [certFrag.resolveUriFragment_eq]
  json_pointer_eval [certFrag]

example : resolveJsonString sampleOrdered certStr.source = .ok (.number "6") := by
  rw [certStr.resolveJsonString_eq]
  json_pointer_eval [certStr]

/-! ## Prefix evaluation cache reuse -/

theorem cachedNested :
    resolve sampleOrdered jptr"/nested" =
      .ok (.object [("x", .number "10"), ("y", .number "20")]) := by
  json_pointer_eval

example : resolve sampleOrdered (jptr"/nested".push "x") = .ok (.number "10") := by
  rw [resolve_push_cached "x" cachedNested]
  json_pointer_eval

example : resolve sampleOrdered (jptr"/nested".append jptr"/y") = .ok (.number "20") := by
  rw [resolve_append_cached cachedNested]
  json_pointer_eval

theorem cachedMissing :
    resolve sampleOrdered jptr"/missing" = .error (.missingMember 0 "missing") := by
  json_pointer_eval

example :
    resolve sampleOrdered (jptr"/missing".append jptr"/deep/0") =
      .error (.missingMember 0 "missing") := by
  exact resolve_append_error_cached cachedMissing

/-! ## Opt-in downstream carrier extension via `@[json_pointer_eval]` -/

/-- A minimal custom JSON-like carrier demonstrating the opt-in `@[json_pointer_eval]` seam. -/
inductive ToyNode where
  | leaf (n : Nat)
  | arr (items : Array ToyNode)
  | obj (fields : List (String × ToyNode))
  deriving BEq, Repr

instance : JsonPointerView ToyNode where
  view
    | .leaf _ => .scalar
    | .arr xs => .array xs
    | .obj fs => .object fs

@[json_pointer_eval] theorem toyNode_view_leaf (n : Nat) :
    JsonPointerView.view (ToyNode.leaf n) = .scalar := rfl

@[json_pointer_eval] theorem toyNode_view_arr (xs : Array ToyNode) :
    JsonPointerView.view (ToyNode.arr xs) = .array xs := rfl

@[json_pointer_eval] theorem toyNode_view_obj (fs : List (String × ToyNode)) :
    JsonPointerView.view (ToyNode.obj fs) = .object fs := rfl

def sampleToy : ToyNode :=
  .obj [("items", .arr #[.leaf 42, .leaf 99])]

example : resolve sampleToy jptr"/items/1" = .ok (.leaf 99) := by
  json_pointer_eval

/-! ## Compile-time syntax rejection guards -/

/-- error: invalid RFC 6901 JSON Pointer: Silmaril.Formats.JsonPointer.ParseError.missingLeadingSlash 'f' -/
#guard_msgs in
#check jptr"foo"

/-- error: invalid RFC 6901 JSON Pointer: Silmaril.Formats.JsonPointer.ParseError.invalidEscape 2 '2' -/
#guard_msgs in
#check jptr"/~2"

/-- error: invalid RFC 6901 URI fragment pointer: Silmaril.Formats.JsonPointer.UriFragmentError.missingLeadingHash -/
#guard_msgs in
#check jptr_frag"/nohash"

/--
error: invalid RFC 6901 URI fragment pointer: Silmaril.Formats.JsonPointer.UriFragmentError.invalidUtf8
  (Silmaril.Formats.JsonPointer.Utf8Error.surrogate 1 55296)
-/
#guard_msgs in
#check jptr_frag"#/%ED%A0%80"

/--
error: invalid RFC 6901 JSON string pointer: Silmaril.Formats.JsonPointer.JsonStringPointerError.invalidJsonString
  (Silmaril.Formats.JsonPointer.JsonStringLiteralError.missingOpeningQuote)
-/
#guard_msgs in
#check jptr_str"/noquotes"

end Silmaril.Formats.JsonPointer.SyntaxExamples
