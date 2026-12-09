module

import Silmaril.Formats.JsonSchema.Load.Thms
meta import Silmaril.Formats.JsonSchema.Load.Defs

/-! Loader and entrypoint examples on real bytes, checked by the kernel (`#guard` for DRISL):
each error class, exact numbers, JSON Pointer references, the unknown-keyword policies, and
short-circuit evaluation. -/

namespace Silmaril.Formats.JsonSchema.Load

open Silmaril.Formats Silmaril.Formats.JsonSchema

private def u (text : String) : Bytes := ⟨text.toUTF8⟩

private def load (text : String) : Except Error Document := loadBytes {} (u text)

private def err (text : String) : Option Error :=
  match load text with | .error e => some e | .ok _ => none

private def kind (text : String) : Option ErrorKind :=
  match load text with | .error e => some e.kind | .ok _ => none

private def run (schema inst : String) : Report :=
  validateJsonText {} prefixRegex 32 (u schema) (u inst)

/-! ## Malformed schema documents -/

example : kind "{\"type\":" = some .malformed := by decide +kernel
example : err "{\"const\":\"\\ud800\"}" = some (.notJson "a string with an unpaired surrogate") := by
  decide +kernel
example : err "{\"type\":\"string\",\"type\":\"number\"}" = some (.duplicateName "" "type") := by
  decide +kernel
example : err "{\"properties\":{\"a\":{\"x\":1,\"x\":2}}}" =
    some (.duplicateName "/properties/a" "x") := by decide +kernel

/-! ## Invalid schema documents (2020-12 meta-schema violations) -/

example : err "5" = some (.invalid "" "" "a schema is an object or a boolean") := by decide +kernel
example : err "{\"minLength\":-1}" =
    some (.invalid "/minLength" "minLength" "not a non-negative integer") := by decide +kernel
example : err "{\"maxLength\":1.5}" =
    some (.invalid "/maxLength" "maxLength" "not a non-negative integer") := by decide +kernel
example : err "{\"type\":\"text\"}" = some (.invalid "/type" "type" "an unknown type name") := by
  decide +kernel
example : err "{\"type\":[\"string\",\"string\"]}" = some (.invalid "/type" "type"
    "not a type name or an array of unique type names") := by decide +kernel
example : err "{\"multipleOf\":0}" =
    some (.invalid "/multipleOf" "multipleOf" "not greater than 0") := by decide +kernel
example : err "{\"allOf\":[]}" = some (.invalid "/allOf" "allOf" "an empty array") := by
  decide +kernel
example : err "{\"required\":[\"a\",\"a\"]}" =
    some (.invalid "/required" "required" "not an array of unique strings") := by decide +kernel
example : err "{\"properties\":{\"a\":3}}" =
    some (.invalid "/properties/a" "" "a schema is an object or a boolean") := by decide +kernel
example : err "{\"items\":{\"$schema\":\"https://json-schema.org/draft/2020-12/schema\"}}" =
    some (.invalid "/items/$schema" "$schema" "$schema below a resource root") := by
  decide +kernel
example : err "{\"$id\":\"https://example.com/s#x\"}" =
    some (.invalid "/$id" "$id" "a non-empty fragment") := by decide +kernel
example : err "{\"$ref\":\"#/$defs/missing\"}" =
    some (.badReference "https://silmaril.invalid/root.json#/$defs/missing") := by
  decide +kernel
example : err "{\"required\":[\"a\"],\"$ref\":\"#/required\"}" =
    some (.invalid "/required" "" "a schema is an object or a boolean") := by
  decide +kernel

/-! ## Unsupported standard keywords and forms: rejected, never ignored

A reference to a resource that is neither in the document nor among the given external documents is
unsupported (`unresolvedResource`): nothing is retrieved. A reference into a known resource that
names nothing is invalid (`badReference`). -/

example : err "{\"unevaluatedProperties\":3}" =
    some (.invalid "/unevaluatedProperties" "" "a schema is an object or a boolean") := by
  decide +kernel
example : err "{\"$dynamicRef\":\"#meta\"}" =
    some (.badReference "https://silmaril.invalid/root.json#meta") := by decide +kernel
example : kind "{\"$vocabulary\":{}}" = some .unsupported := by decide +kernel
example : err "{\"$ref\":\"other.json#/a\"}" =
    some (.unresolvedResource "https://silmaril.invalid/other.json") := by decide +kernel
example : err "{\"$schema\":\"http://json-schema.org/draft-07/schema#\"}" =
    some (.unsupported "/$schema" "$schema") := by decide +kernel
example : err "{\"$schema\":\"https://json-schema.org/draft/2020-12/schema\",\"$defs\":{\"a\":{\"$id\":\"a.json\",\"$schema\":\"http://json-schema.org/draft-07/schema#\"}}}" =
    some (.unsupported "/$defs/a/$schema" "$schema") := by decide +kernel

/-! ## Unknown keywords: annotations by default, rejected on request -/

example : run "{\"x-origin\":\"tool\",\"dependencies\":{\"a\":[\"b\"]}}" "{\"a\":1}" =
    .outcome .valid := by decide +kernel
example : (match loadBytes { unknown := .reject } (u "{\"x-origin\":\"tool\"}") with
    | .error e => some e | .ok _ => none) = some (.unknownKeyword "/x-origin" "x-origin") := by
  decide +kernel
example : kind "{\"title\":3}" = some .invalid := by decide +kernel
example : run "{\"format\":\"email\",\"title\":\"t\",\"$comment\":\"c\"}" "\"not an email\"" =
    .outcome .valid := by decide +kernel

/-! ## Exact numbers -/

example : run "{\"multipleOf\":0.1}" "0.3" = .outcome .valid := by decide +kernel
example : run "{\"multipleOf\":0.1}" "0.35" = .outcome .invalid := by decide +kernel
example : run "{\"maximum\":1e400}" "9.99e399" = .outcome .valid := by decide +kernel
example : run "{\"type\":\"integer\",\"const\":1}" "1.0e0" = .outcome .valid := by decide +kernel
example : run "{\"maxLength\":2.0}" "\"ab\"" = .outcome .valid := by decide +kernel
example : run "{\"exclusiveMinimum\":0}" "-0" = .outcome .invalid := by decide +kernel

/-! ## JSON Pointer references -/

example : run "{\"properties\":{\"a\":{\"type\":\"string\"},\"b\":{\"$ref\":\"#/properties/a\"}}}"
    "{\"b\":1}" = .outcome .invalid := by decide +kernel
example : run "{\"allOf\":[{\"minimum\":3}],\"items\":{\"$ref\":\"#/allOf/0\"}}" "[3,2]" =
    .outcome .invalid := by decide +kernel
example : run "{\"$defs\":{\"a/b\":{\"const\":1},\"c%d\":{\"const\":2}},\"anyOf\":[{\"$ref\":\"#/$defs/a~1b\"},{\"$ref\":\"#/$defs/c%25d\"}]}"
    "2" = .outcome .valid := by decide +kernel
example : run "{\"type\":\"object\",\"additionalProperties\":{\"$ref\":\"#\"}}"
    "{\"a\":{\"b\":{}},\"c\":{}}" = .outcome .valid := by decide +kernel
example : run "{\"type\":\"object\",\"additionalProperties\":{\"$ref\":\"#\"}}"
    "{\"a\":{\"b\":1}}" = .outcome .invalid := by decide +kernel
example : run "{\"properties\":{\"p\":{\"$defs\":{\"n\":{\"type\":\"null\"}}}},\"items\":{\"$ref\":\"#/properties/p/$defs/n\"}}"
    "[null,0]" = .outcome .invalid := by decide +kernel
example : run "{\"$id\":\"https://example.com/s.json\",\"$schema\":\"https://json-schema.org/draft/2020-12/schema\",\"type\":\"string\"}"
    "\"s\"" = .outcome .valid := by decide +kernel

/-! ## Resources, anchors and external documents -/

private def runWith (schema inst : String) (ext : List (String × String)) : Report :=
  validateJsonTextWith {} prefixRegex 32 defaultBase (ext.map fun e => (e.1, u e.2)) (u schema)
    (u inst)

example : run "{\"$ref\":\"#foo\",\"$defs\":{\"A\":{\"$anchor\":\"foo\",\"type\":\"integer\"}}}"
    "\"a\"" = .outcome .invalid := by decide +kernel
/-- An embedded resource, addressed by its absolute URI and an anchor inside it. -/
example : run ("{\"$id\":\"http://localhost:1234/root\",\"allOf\":[{\"$ref\":" ++
    "\"http://localhost:1234/nested.json#foo\"}],\"$defs\":{\"A\":{\"$id\":\"nested.json\"," ++
    "\"$defs\":{\"B\":{\"$anchor\":\"foo\",\"type\":\"integer\"}}}}}") "1" = .outcome .valid := by
  decide +kernel
/-- A relative `$ref` resolves against the nearest `$id`, and `$id` against its parent's base. -/
example : run ("{\"$id\":\"http://x/a/b.json\",\"items\":{\"$id\":\"c/\",\"$ref\":\"d.json\"}," ++
    "\"$defs\":{\"d\":{\"$id\":\"http://x/a/c/d.json\",\"type\":\"string\"}}}") "[1]" =
    .outcome .invalid := by decide +kernel
/-- `$dynamicAnchor` names a plain anchor for `$ref`; only `$dynamicRef` is unsupported. -/
example : run "{\"$ref\":\"#d\",\"$defs\":{\"x\":{\"$dynamicAnchor\":\"d\",\"minimum\":2}}}" "1" =
    .outcome .invalid := by decide +kernel
/-- External documents, given as bytes with their retrieval URIs. -/
example : runWith "{\"$ref\":\"http://localhost:1234/integer.json\"}" "1"
    [("http://localhost:1234/integer.json", "{\"type\":\"integer\"}")] = .outcome .valid := by
  decide +kernel
example : runWith "{\"$ref\":\"http://localhost:1234/tree.json#/$defs/n\"}" "\"s\""
    [("http://localhost:1234/tree.json", "{\"$defs\":{\"n\":{\"type\":\"number\"}}}")] =
    .outcome .invalid := by decide +kernel
/-- `$id` in an `enum` value or an unknown keyword is not an identifier. -/
example : err "{\"enum\":[{\"$id\":\"x.json\"}],\"x-k\":{\"$id\":\"x.json\"},\"$ref\":\"x.json\"}" =
    some (.unresolvedResource "https://silmaril.invalid/x.json") := by decide +kernel

example : err "{\"properties\":{\"a\":{\"$anchor\":\"1x\"}}}" =
    some (.invalid "/properties/a/$anchor" "$anchor" "not a plain-name anchor") := by decide +kernel
example : err "{\"$defs\":{\"a\":{\"$id\":\"x.json\"},\"b\":{\"$id\":\"x.json\"}}}" =
    some (.duplicateIdentifier "https://silmaril.invalid/x.json") := by decide +kernel
example : err "{\"$ref\":\"#anchor\"}" =
    some (.badReference "https://silmaril.invalid/root.json#anchor") := by decide +kernel

/-! ## Dynamic references -/

/-- The outermost resource in scope with `$dynamicAnchor "node"` wins: the root extends the
generic list, so its items must be strings. -/
private def genericList : String :=
  "{\"$id\":\"http://x/list\",\"$dynamicAnchor\":\"node\",\"items\":{\"$dynamicRef\":\"#node\"}}"

example : runWith ("{\"$id\":\"http://x/strings\",\"$ref\":\"list\",\"$defs\":{\"n\":" ++
    "{\"$dynamicAnchor\":\"node\",\"type\":\"string\"}}}") "[\"a\",1]"
    [("http://x/list", genericList)] = .outcome .invalid := by decide +kernel
example : runWith ("{\"$id\":\"http://x/strings\",\"$ref\":\"list\",\"$defs\":{\"n\":" ++
    "{\"$dynamicAnchor\":\"node\",\"type\":\"string\"}}}") "[\"a\",\"b\"]"
    [("http://x/list", genericList)] = .outcome .valid := by decide +kernel
/-- Without an outer dynamic anchor, the static target is used: the generic list accepts any item
that is again a generic-list instance or not an array. -/
example : runWith "{\"$ref\":\"http://x/list\"}" "[1,[2]]" [("http://x/list", genericList)] =
    .outcome .valid := by decide +kernel
/-- A `$dynamicRef` whose target is a plain `$anchor` behaves like `$ref`. -/
example : run ("{\"$id\":\"http://x/a\",\"$dynamicRef\":\"#t\",\"$defs\":{\"t\":" ++
    "{\"$anchor\":\"t\",\"type\":\"integer\"}}}") "\"s\"" = .outcome .invalid := by
  decide +kernel

/-! ## Annotations: `unevaluatedItems` and `unevaluatedProperties` -/

example : run "{\"properties\":{\"a\":true},\"unevaluatedProperties\":false}" "{\"a\":1,\"b\":2}" =
    .outcome .invalid := by decide +kernel
/-- Annotations of successful in-place subschemas count. -/
example : run ("{\"allOf\":[{\"properties\":{\"b\":true}}],\"properties\":{\"a\":true}," ++
    "\"unevaluatedProperties\":false}") "{\"a\":1,\"b\":2}" = .outcome .valid := by decide +kernel
/-- Annotations of a failing `anyOf` branch are dropped. -/
example : run ("{\"anyOf\":[{\"properties\":{\"b\":{\"type\":\"string\"}},\"required\":[\"b\"]}," ++
    "{\"properties\":{\"c\":true}}],\"unevaluatedProperties\":false}") "{\"b\":2,\"c\":1}" =
    .outcome .invalid := by decide +kernel
/-- `not` contributes no annotations, even when its subschema has some. -/
example : run "{\"not\":{\"not\":{\"properties\":{\"a\":true}}},\"unevaluatedProperties\":false}"
    "{\"a\":1}" = .outcome .invalid := by decide +kernel
/-- An `if` without `then`/`else` contributes its annotations when it succeeds. -/
example : run "{\"if\":{\"properties\":{\"a\":{\"const\":1}}},\"unevaluatedProperties\":false}"
    "{\"a\":1}" = .outcome .valid := by decide +kernel
/-- Annotations flow through `$ref`. -/
example : run ("{\"$ref\":\"#/$defs/a\",\"$defs\":{\"a\":{\"properties\":{\"a\":true}}}," ++
    "\"unevaluatedProperties\":false}") "{\"a\":1}" = .outcome .valid := by decide +kernel
/-- `prefixItems` and `contains` evaluate indices. -/
example : run "{\"prefixItems\":[true],\"contains\":{\"type\":\"string\"},\"unevaluatedItems\":false}"
    "[1,\"x\",\"y\"]" = .outcome .valid := by decide +kernel
example : run "{\"prefixItems\":[true],\"contains\":{\"type\":\"string\"},\"unevaluatedItems\":false}"
    "[1,\"x\",2]" = .outcome .invalid := by decide +kernel
/-- Annotations stay at their instance location: `items` of a nested array does not evaluate the
outer array. -/
example : run "{\"prefixItems\":[{\"items\":true}],\"unevaluatedItems\":false}" "[[1],2]" =
    .outcome .invalid := by decide +kernel

/-! ## Short-circuit evaluation -/

/-- `else` refers to itself forever; the untaken branch does not matter. -/
example : run "{\"if\":true,\"then\":true,\"else\":{\"$ref\":\"#/else\"}}" "1" = .outcome .valid := by
  decide +kernel
/-- `anyOf` with a witness before a looping branch. -/
example : run "{\"anyOf\":[true,{\"$ref\":\"#/anyOf/1\"}]}" "1" = .outcome .valid := by
  decide +kernel
/-- A failing conjunct decides a schema object even next to a looping one. -/
example : run "{\"type\":\"string\",\"$ref\":\"#/$defs/l\",\"$defs\":{\"l\":{\"$ref\":\"#/$defs/l\"}}}"
    "1" = .outcome .invalid := by decide +kernel
/-- A loop that the verdict needs stays undecided. -/
example : run "{\"$ref\":\"#/$defs/l\",\"$defs\":{\"l\":{\"$ref\":\"#/$defs/l\"}}}" "1" =
    .outcome .undecided := by decide +kernel
/-- A pattern outside the oracle's fragment leaves the verdict undecided only when needed. -/
example : run "{\"pattern\":\"^a*$\"}" "\"aa\"" = .outcome .undecided := by decide +kernel
example : run "{\"pattern\":\"^a*$\",\"maxLength\":1}" "\"aa\"" = .outcome .invalid := by
  decide +kernel

private def loopDoc : Document :=
  ⟨[("l", Schema.ref "l")],
    .obj [.ifSchema (.bool true), .thenSchema (.bool true), .elseSchema (Schema.ref "l")]⟩

private theorem loop_strict (n : Nat) :
    evalStrict (Dialect.json prefixRegex) loopDoc n (Schema.ref "l") .null = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Verdict.strict .all [(some (Plan.all [(Schema.ref "l", (.null : Json))])).bind
      (Plan.runWith Verdict.strict (evalStrict (Dialect.json prefixRegex) loopDoc n))] = none
    simp [Plan.runWith, Plan.all, ih, Verdict.strict]

/-- Eager evaluation never decides the self-referential `else`; `eval` does. -/
example (n : Nat) :
    evalStrict (Dialect.json prefixRegex) loopDoc n loopDoc.root .null = none := by
  cases n with
  | zero => rfl
  | succ n =>
    show Verdict.strict .all [Verdict.strict .cond
      [evalStrict (Dialect.json prefixRegex) loopDoc n (.bool true) .null,
        evalStrict (Dialect.json prefixRegex) loopDoc n (.bool true) .null,
        evalStrict (Dialect.json prefixRegex) loopDoc n (Schema.ref "l") .null],
      Verdict.strict (.count 0 none) [], Verdict.strict (.count 0 none) []] = none
    rw [loop_strict n]
    cases evalStrict (Dialect.json prefixRegex) loopDoc n (.bool true) .null <;> rfl

example : eval (Dialect.json prefixRegex) loopDoc 2 loopDoc.root .null = some true := by
  decide +kernel

/-! ## Malformed instances and DRISL instances -/

example : run "true" "{\"a\":1,\"a\":2}" = .instanceMalformed "repeated member name a at " := by
  decide +kernel
example : run "true" "[1,]" = .instanceMalformed "not an RFC 8259 JSON text" := by decide +kernel

private def cid : List UInt8 := [0xD8, 0x2A, 0x58, 0x25, 0x00, 0x01, 0x55, 0x12, 0x20] ++
  List.replicate 32 0

-- `{"src": CID}` in DRISL against a DASL schema written as JSON text.
#guard validateDrisl .dasl prefixRegex 16
    (u "{\"type\":\"object\",\"required\":[\"src\"],\"properties\":{\"src\":{\"type\":\"cid-link\"}}}")
    ([0xA1, 0x63] ++ "src".toUTF8.toList ++ cid) == .outcome .valid
#guard validateDrisl .dasl prefixRegex 16
    (u "{\"properties\":{\"src\":{\"type\":\"string\"}}}")
    ([0xA1, 0x63] ++ "src".toUTF8.toList ++ cid) == .outcome .invalid
#guard validateDrisl .dasl prefixRegex 16 (u "true") [0xA1, 0x63] ==
    .instanceMalformed "not deterministic DRISL with this CID profile"
-- `cid-link` is a type name only under the DASL options.
#guard validateJsonText {} prefixRegex 16 (u "{\"type\":\"cid-link\"}") (u "1") ==
    .schemaError (.invalid "/type" "type" "an unknown type name")

end Silmaril.Formats.JsonSchema.Load
