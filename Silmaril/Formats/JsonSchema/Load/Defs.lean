module

public import Silmaril.Formats.JsonSchema.Dasl.Defs
public import Silmaril.Formats.JsonSchema.Uri.Defs
public import Silmaril.Formats.JsonSchema.Annotation.Defs

/-!
# Loading 2020-12 schema documents from JSON bytes

`loadBytes` reads a schema document with the repository's RFC 8259 parser (`JsonWire.parse?`).
Numbers are read as exact decimals (`Dasl.decimalRat`): `1e400`, `0.1` and `-0` are their
mathematical values, and no binary floating point is involved. The result is a `Document`, or
an `Error` in one of three classes (`Error.kind`):

* **malformed**: the bytes are not one RFC 8259 JSON text, a string contains an unpaired
  surrogate (Core §4.2.1 strings are code points), or an object repeats a member name (Core
  §4.2.1 leaves its meaning undefined);
* **invalid**: the JSON is not a 2020-12 schema in the implemented fragment. A schema is not an
  object or boolean, a keyword value violates the 2020-12 meta-schema (`"minLength": -1`,
  `"type": "text"`, `"multipleOf": 0`, an empty `allOf`, non-unique `required`, a `$id` with a
  non-empty fragment, an `$anchor` that is not a plain name), `$schema` appears below a resource
  root, two locations claim one URI or anchor, or a `$ref` into a known resource names nothing;
* **unsupported**: the document uses a standard 2020-12 keyword or form outside this slice:
  `$vocabulary`, a `$schema` naming another dialect, or a `$ref` to a resource that is neither in the document nor among the given
  external documents (`unresolvedResource`; nothing is retrieved). These are rejected, never
  treated as unknown keywords: ignoring them would accept instances the specification rejects.

**Resources and references** (Core §8.2). The main document has a retrieval URI (`base`,
`defaultBase` when none is given) and the caller may pass external documents with their
retrieval URIs. A keyword-aware walk (`collect`) finds every schema location, its base URI, the
resources (`$id`, resolved against the enclosing base with RFC 3986, `Uri`) and the anchors
(`$anchor`, and `$dynamicAnchor`, which `$ref` treats as a plain anchor). `$id` inside an `enum`
or `const` value or an unknown keyword is not an identifier. Each `$ref` is resolved against
the base of its schema object to an absolute URI with a JSON Pointer or anchor fragment
(`refKey?`), the target is located (`target?`), loaded with its own base, and stored in
`Document.defs` under that key.

**Unknown keywords** (no 2020-12 vocabulary defines them, e.g. `x-origin`, or draft-07's
`definitions`, `dependencies` and `additionalItems`). Under `UnknownPolicy.annotate`, the
default, they are annotations, as Core §4.3.1 recommends, and assert nothing. Under
`UnknownPolicy.reject` they are an error of class `unsupported`. A draft-07 keyword is not
given its draft-07 meaning under either policy.

The programmer-facing entrypoints return a `Report` that separates schema errors, malformed
instances, and the three outcomes `valid`, `invalid` and `undecided` (fuel, or a pattern
outside the regex oracle).
-/

@[expose] public section

namespace Silmaril.Formats.JsonSchema.Load

open Silmaril.Formats Silmaril.Formats.JsonSchema

inductive ErrorKind where
  | malformed | invalid | unsupported
  deriving DecidableEq, Repr

/-- Why a schema document was not loaded. `path` is the JSON Pointer of the location. -/
inductive Error where
  /-- Not one RFC 8259 JSON text, or a string with an unpaired surrogate. -/
  | notJson (reason : String)
  /-- An object repeats the member name `name`. -/
  | duplicateName (path name : String)
  /-- The value of `keyword` (empty: the schema itself) violates the 2020-12 meta-schema. -/
  | invalid (path keyword reason : String)
  /-- A `$ref` into a known resource whose JSON Pointer or anchor names nothing. -/
  | badReference (target : String)
  /-- Two different locations claim the same resource URI or anchor. -/
  | duplicateIdentifier (uri : String)
  /-- A `$ref` to a resource that is neither in the document nor among the given external
  documents; nothing is retrieved. -/
  | unresolvedResource (uri : String)
  /-- A standard 2020-12 keyword or form outside the implemented slice. -/
  | unsupported (path keyword : String)
  /-- A keyword no 2020-12 vocabulary defines, under `UnknownPolicy.reject`. -/
  | unknownKeyword (path keyword : String)
  deriving DecidableEq, Repr

def Error.kind : Error → ErrorKind
  | .notJson _ | .duplicateName _ _ => .malformed
  | .invalid _ _ _ | .badReference _ | .duplicateIdentifier _ => .invalid
  | .unsupported _ _ | .unknownKeyword _ _ | .unresolvedResource _ => .unsupported

inductive UnknownPolicy where
  | annotate | reject
  deriving DecidableEq, Repr

structure Options where
  /-- Names accepted by `type` besides the seven of Validation §6.1.1. -/
  extraTypes : List String := []
  unknown : UnknownPolicy := .annotate

/-- The DASL options: `bytes` and `cid-link` are type names. -/
def Options.dasl : Options := { extraTypes := ["bytes", "cid-link"] }

def metaSchema : String := "https://json-schema.org/draft/2020-12/schema"

def jsonTypes : List String := ["null", "boolean", "object", "array", "number", "string", "integer"]

/-- Annotation-only keywords of the 2020-12 vocabularies (meta-data, format-annotation, content,
`$comment`) whose value is a string. -/
def stringAnnotations : List String :=
  ["title", "description", "format", "contentEncoding", "contentMediaType", "$comment"]

def boolAnnotations : List String := ["deprecated", "readOnly", "writeOnly"]

/-- Standard 2020-12 keywords outside the slice. -/
def unsupportedKeywords : List String :=
  ["$vocabulary"]

/-- Keywords whose value is a subschema, an array of subschemas, or an object of subschemas. -/
def schemaKeywords : List String :=
  ["not", "if", "then", "else", "items", "contains", "additionalProperties", "propertyNames",
    "contentSchema", "unevaluatedItems", "unevaluatedProperties"]
def arrayKeywords : List String := ["allOf", "anyOf", "oneOf", "prefixItems"]
def mapKeywords : List String := ["properties", "patternProperties", "dependentSchemas", "$defs"]

/-- The base URI used when the caller gives none (Core §9.1.1 lets implementations choose). The
`.invalid` top-level domain is reserved, so it names no real resource. -/
def defaultBase : String := "https://silmaril.invalid/root.json"

/-! ## JSON Pointer -/

def escapeToken (k : String) : String :=
  String.ofList (k.toList.flatMap fun | '~' => ['~', '0'] | '/' => ['~', '1'] | c => [c])

def child (path k : String) : String := path ++ "/" ++ escapeToken k

/-- Decimal digits of a natural number (an array index token). -/
def decimal (n : Nat) : String :=
  String.ofList (go (n + 1) n [])
where
  go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | fuel + 1, m, acc =>
      let acc' := Char.ofNat ('0'.toNat + m % 10) :: acc
      if m < 10 then acc' else go fuel (m / 10) acc' 

def unescapeToken? : List Char → Option (List Char)
  | [] => some []
  | '~' :: '0' :: cs => ('~' :: ·) <$> unescapeToken? cs
  | '~' :: '1' :: cs => ('/' :: ·) <$> unescapeToken? cs
  | '~' :: _ => none
  | c :: cs => (c :: ·) <$> unescapeToken? cs

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The UTF-8 bytes of a character. -/
def utf8Encode (c : Char) : List UInt8 :=
  let n := c.toNat
  if n < 0x80 then [UInt8.ofNat n]
  else if n < 0x800 then [UInt8.ofNat (0xC0 + n / 64), UInt8.ofNat (0x80 + n % 64)]
  else if n < 0x10000 then
    [UInt8.ofNat (0xE0 + n / 4096), UInt8.ofNat (0x80 + n / 64 % 64), UInt8.ofNat (0x80 + n % 64)]
  else [UInt8.ofNat (0xF0 + n / 262144), UInt8.ofNat (0x80 + n / 4096 % 64),
    UInt8.ofNat (0x80 + n / 64 % 64), UInt8.ofNat (0x80 + n % 64)]

/-- Percent-decode a URI fragment to bytes (each other character as its UTF-8 bytes). -/
def percentDecode? : List Char → Option (List UInt8)
  | [] => some []
  | '%' :: h :: l :: cs => do
    let byte := (← hexDigit? h) * 16 + (← hexDigit? l)
    (UInt8.ofNat byte :: ·) <$> percentDecode? cs
  | '%' :: _ => none
  | c :: cs => (utf8Encode c ++ ·) <$> percentDecode? cs

/-- Strict UTF-8 decoding (shortest forms, no surrogates, at most U+10FFFF). -/
def utf8Decode? : List UInt8 → Option (List Char)
  | [] => some []
  | b :: bs =>
    let n := b.toNat
    if n < 0x80 then (Char.ofNat n :: ·) <$> utf8Decode? bs
    else match bs with
      | c :: cs =>
        let cn := c.toNat
        if 0xC2 ≤ n ∧ n ≤ 0xDF ∧ 0x80 ≤ cn ∧ cn ≤ 0xBF then
          (Char.ofNat ((n - 0xC0) * 64 + (cn - 0x80)) :: ·) <$> utf8Decode? cs
        else match cs with
          | d :: ds =>
            let dn := d.toNat
            let v3 := (n - 0xE0) * 4096 + (cn - 0x80) * 64 + (dn - 0x80)
            if 0xE0 ≤ n ∧ n ≤ 0xEF ∧ 0x80 ≤ cn ∧ cn ≤ 0xBF ∧ 0x80 ≤ dn ∧ dn ≤ 0xBF ∧
                0x800 ≤ v3 ∧ ¬ (0xD800 ≤ v3 ∧ v3 ≤ 0xDFFF) then
              (Char.ofNat v3 :: ·) <$> utf8Decode? ds
            else match ds with
              | e :: es =>
                let en := e.toNat
                let v4 := (n - 0xF0) * 262144 + (cn - 0x80) * 4096 + (dn - 0x80) * 64 + (en - 0x80)
                if 0xF0 ≤ n ∧ n ≤ 0xF4 ∧ 0x80 ≤ cn ∧ cn ≤ 0xBF ∧ 0x80 ≤ dn ∧ dn ≤ 0xBF ∧
                    0x80 ≤ en ∧ en ≤ 0xBF ∧ 0x10000 ≤ v4 ∧ v4 ≤ 0x10FFFF then
                  (Char.ofNat v4 :: ·) <$> utf8Decode? es
                else none
              | [] => none
          | [] => none
      | [] => none

/-- Split at every `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: cs => [] :: splitSlash cs
  | c :: cs => match splitSlash cs with
    | t :: ts => (c :: t) :: ts
    | [] => [[c]]

/-- The tokens of a decoded pointer `"/a/b"`. -/
def tokens? (pointer : String) : Option (List String) :=
  match pointer.toList with
  | [] => some []
  | '/' :: rest => (splitSlash rest).mapM fun t => String.ofList <$> unescapeToken? t
  | _ => none

/-- An array index token: decimal, no leading zero. -/
def index? (t : String) : Option Nat :=
  match t.toList with
  | ['0'] => some 0
  | c :: cs =>
    if c ≠ '0' ∧ (c :: cs).all (fun d => '0' ≤ d ∧ d ≤ '9') then
      some ((c :: cs).foldl (fun a d => a * 10 + (d.toNat - '0'.toNat)) 0)
    else none
  | [] => none

def resolve? : Json → List String → Option Json
  | v, [] => some v
  | .object ms, t :: ts => (Inst.lookup ms t).bind (resolve? · ts)
  | .array xs, t :: ts => (index? t).bind fun i => xs[i]?.bind (resolve? · ts)
  | _, _ :: _ => none

/-! ## Values -/

def natValue? : Json → Option Nat
  | .number q => if q.den = 1 ∧ 0 ≤ q then some q.num.toNat else none
  | _ => none

def stringList? : Json → Option (List String)
  | .array xs => xs.mapM fun | .string s => some s | _ => none
  | _ => none

def uniqueStrings? (v : Json) : Option (List String) :=
  (stringList? v).bind fun ss => if ss.Nodup then some ss else none

/-- The first member name that repeats an earlier one. -/
def repeated? (ms : List (String × Json)) : Option String :=
  go [] ms
where
  go (seen : List String) : List (String × Json) → Option String
    | [] => none
    | (k, _) :: ms => if seen.contains k then some k else go (k :: seen) ms

mutual
/-- The JSON Pointer and name of the first repeated member name, if any. -/
def duplicate? (path : String) : Json → Option (String × String)
  | .array xs => duplicateItems? path 0 xs
  | .object ms => (repeated? ms).map (path, ·) |>.orElse fun _ => duplicateMembers? path ms
  | _ => none

def duplicateItems? (path : String) : Nat → List Json → Option (String × String)
  | _, [] => none
  | i, x :: xs => (duplicate? (child path (decimal i)) x).orElse fun _ =>
      duplicateItems? path (i + 1) xs

def duplicateMembers? (path : String) : List (String × Json) → Option (String × String)
  | [] => none
  | (k, x) :: ms => (duplicate? (child path k) x).orElse fun _ => duplicateMembers? path ms
end

/-! ## Identifiers -/

/-- The `$id` member of a schema object, when it is a string. -/
def idOf? (ms : List (String × Json)) : Option String :=
  match Inst.lookup ms "$id" with
  | some (.string s) => some s
  | _ => none

/-- The base URI inside a schema object with members `ms`, whose enclosing base is `base`. -/
def baseOf (base : String) (ms : List (String × Json)) : String :=
  match idOf? ms with
  | some s => (resolveUri base s).withoutFragment.render
  | none => base

def isLetter (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')
def isDigitChar (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- `^[A-Za-z_][-A-Za-z0-9._]*$`, the anchor syntax of the 2020-12 meta-schema. -/
def anchorName (s : String) : Bool :=
  match s.toList with
  | c :: cs => (isLetter c || c == '_') &&
      cs.all fun d => isLetter d || isDigitChar d || d == '-' || d == '.' || d == '_'
  | [] => false

/-- The name of the target of `$ref` value `r` under base `base`: the absolute resource URI,
`#`, and either the decoded JSON Pointer (empty or starting with `/`) or the anchor name.
`none` for a malformed percent-encoding. -/
def refKey? (base r : String) : Option String :=
  let u := resolveUri base r
  let res := u.withoutFragment.render
  match u.fragment with
  | none => some (res ++ "#")
  | some f => match f.toList with
    | [] => some (res ++ "#")
    | '/' :: _ => (percentDecode? f.toList).bind fun bytes =>
        (utf8Decode? bytes).map fun cs => res ++ "#" ++ String.ofList cs
    | _ => some (res ++ "#" ++ f)

/-- A location: a document index and a JSON Pointer in it. -/
abbrev Loc := Nat × String

/-- What the identifier walk finds: resources (absolute URI ↦ location), anchors
(`uri#name` ↦ location), and the base URI of every schema location. -/
structure Registry where
  resources : List (String × Loc) := []
  anchors : List (String × Loc) := []
  bases : List (Loc × String) := []
  /-- The anchors made by `$dynamicAnchor` (also in `anchors`). -/
  dynAnchors : List (String × Loc) := []
  /-- The statically resolved keys of every `$dynamicRef`. -/
  dynRefs : List String := []

def Registry.append (a b : Registry) : Registry :=
  ⟨a.resources ++ b.resources, a.anchors ++ b.anchors, a.bases ++ b.bases,
    a.dynAnchors ++ b.dynAnchors, a.dynRefs ++ b.dynRefs⟩

def anchorsOf (base : String) (loc : Loc) (ms : List (String × Json)) : List (String × Loc) :=
  ["$anchor", "$dynamicAnchor"].filterMap fun k => match Inst.lookup ms k with
    | some (.string a) => some (base ++ "#" ++ a, loc)
    | _ => none

def dynAnchorsOf (base : String) (loc : Loc) (ms : List (String × Json)) :
    List (String × Loc) :=
  match Inst.lookup ms "$dynamicAnchor" with
  | some (.string a) => [(base ++ "#" ++ a, loc)]
  | _ => []

def dynRefsOf (base : String) (ms : List (String × Json)) : List String :=
  match Inst.lookup ms "$dynamicRef" with
  | some (.string r) => (refKey? base r).toList
  | _ => []

mutual
/-- Walk the schema locations of document `doc` (keyword-aware: values of unknown keywords,
`enum` and `const` are not schemas), recording identifiers and bases. -/
def collect (doc : Nat) (base path : String) : Json → Registry
  | .object ms =>
    let b := baseOf base ms
    let here : Registry := ⟨if (idOf? ms).isSome then [(b, (doc, path))] else [],
      anchorsOf b (doc, path) ms, [((doc, path), b)], dynAnchorsOf b (doc, path) ms,
      dynRefsOf b ms⟩
    here.append (collectMembers doc b path ms)
  | _ => ⟨[], [], [((doc, path), base)], [], []⟩

def collectMembers (doc : Nat) (base path : String) : List (String × Json) → Registry
  | [] => {}
  | m :: rest => (collectKeyword doc base path m).append (collectMembers doc base path rest)

def collectKeyword (doc : Nat) (base path : String) : String × Json → Registry
  | (k, v) =>
    if schemaKeywords.contains k then collect doc base (child path k) v
    else if arrayKeywords.contains k then
      match v with
      | .array xs => collectItems doc base (child path k) 0 xs
      | _ => {}
    else if mapKeywords.contains k then
      match v with
      | .object ms => collectNamed doc base (child path k) ms
      | _ => {}
    else {}

def collectItems (doc : Nat) (base path : String) : Nat → List Json → Registry
  | _, [] => {}
  | i, x :: xs => (collect doc base (child path (decimal i)) x).append
      (collectItems doc base path (i + 1) xs)

def collectNamed (doc : Nat) (base path : String) : List (String × Json) → Registry
  | [] => {}
  | (k, x) :: ms => (collect doc base (child path k) x).append (collectNamed doc base path ms)
end

/-- A name bound to two different locations. -/
def conflict? : List (String × Loc) → Option String
  | [] => none
  | (k, l) :: rest => if rest.any (fun e => e.1 == k && e.2 != l) then some k else conflict? rest

/-- `p` is `q` or an ancestor of it, as JSON Pointers. -/
def ancestor (p q : String) : Bool := p == q || (p ++ "/").toList.isPrefixOf q.toList

/-- The base URI at a location: recorded, or else that of the nearest recorded ancestor. -/
def baseAt (reg : Registry) (loc : Loc) : Option String :=
  match reg.bases.lookup loc with
  | some b => some b
  | none => (reg.bases.foldl (fun best e =>
      if e.1.1 == loc.1 && ancestor e.1.2 loc.2 then
        match best with
        | some (p, _) => if p.length < e.1.2.length then some (e.1.2, e.2) else best
        | none => some (e.1.2, e.2)
      else best) none).map (·.2)

/-! ## Schemas -/

/-! ## Dynamic scope (Core §8.2.3.2, §7.1)

The dynamic scope is the sequence of schema resources entered during evaluation. `$dynamicRef`
reads only one thing from it: for an anchor name `n`, the *outermost* (first entered) resource
that has a `$dynamicAnchor` named `n`. Entering more resources never changes that resource once
it is set. So the scope is summarised by a `Ctx`, which gives the first such resource for each
name that some `$dynamicRef` can use dynamically (`Dyn.names`). There are finitely many contexts,
and the loader specialises each reference target to the context it is reached in. The core
semantics (`eval`, `evalA`) needs no change. A document without such a `$dynamicRef` has no
names, so every context is empty and reference names are exactly the static keys. -/

/-- The dynamic-anchor names that `$dynamicRef` can resolve dynamically: those of a
`$dynamicRef` whose static target was made by `$dynamicAnchor` (the "bookend"). -/
structure Dyn where
  names : List String
  anchors : List String

/-- For each of `Dyn.names`, in order, the outermost resource in scope with that dynamic anchor. -/
abbrev Ctx := List (Option String)

def nub : List String → List String
  | [] => []
  | x :: xs => if xs.contains x then nub xs else x :: nub xs

/-- The plain-name fragment of a key `uri#name`, if it is one. -/
def anchorFragment (key : String) : Option String :=
  match (Uri.splitFirst '#' key.toList).2 with
  | some (c :: cs) => if c == '/' then none else some (String.ofList (c :: cs))
  | _ => none

def Dyn.ofRegistry (reg : Registry) : Dyn :=
  let anchors := reg.dynAnchors.map (·.1)
  ⟨nub (reg.dynRefs.filterMap fun k => if anchors.contains k then anchorFragment k else none),
    anchors⟩

def Dyn.empty (d : Dyn) : Ctx := d.names.map fun _ => none

/-- Enter resource `r`: it becomes the outermost definer of each name it is first to define. -/
def Dyn.enter (d : Dyn) (ctx : Ctx) (r : String) : Ctx :=
  (d.names.zip ctx).map fun (n, c) =>
    match c with
    | some x => some x
    | none => if d.anchors.contains (r ++ "#" ++ n) then some r else none

def ctxSep : Char := Char.ofNat 1
def nameSep : Char := Char.ofNat 0

def encodeCtx : Ctx → List Char
  | [] => []
  | [c] => (match c with | some r => '+' :: r.toList | none => ['-'])
  | c :: cs => (match c with | some r => '+' :: r.toList | none => ['-']) ++ ctxSep :: encodeCtx cs

/-- The name of a reference target: the static key when no name is dynamic, otherwise the
context, whether the reference is dynamic, and the key. -/
def Dyn.name (d : Dyn) (ctx : Ctx) (dynamic : Bool) (key : String) : String :=
  if d.names.isEmpty then key
  else String.ofList (encodeCtx ctx ++ nameSep :: (if dynamic then 'D' else 'S') :: key.toList)

def splitChar (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | d :: ds => if d == c then [] :: splitChar c ds else
    match splitChar c ds with
    | t :: ts => (d :: t) :: ts
    | [] => [[d]]

/-- Read back `Dyn.name`: the context, whether the reference is dynamic, and the key. -/
def Dyn.decode (d : Dyn) (name : String) : Ctx × Bool × String :=
  if d.names.isEmpty then (d.empty, false, name) else
  let (c, rest) := Uri.splitFirst nameSep name.toList
  let ctx := (splitChar ctxSep c).map fun
    | '+' :: r => some (String.ofList r)
    | _ => none
  match rest.getD [] with
  | m :: key => (ctx, m == 'D', String.ofList key)
  | [] => (ctx, false, "")

/-- The key a reference resolves to in context `ctx`: for a dynamic reference whose static target
was made by `$dynamicAnchor`, the same anchor in the outermost resource in scope that has it. -/
def Dyn.resolve (d : Dyn) (ctx : Ctx) (dynamic : Bool) (key : String) : String :=
  if dynamic && d.anchors.contains key then
    match anchorFragment key with
    | some n =>
      match ((d.names.zip ctx).lookup n).join with
      | some r => r ++ "#" ++ n
      | none => key
    | none => key
  else key

section
variable (o : Options) (dyn : Dyn)

/-- Fail with `invalid` unless `ok`. -/
def require (ok : Bool) (path keyword reason : String) : Except Error Unit :=
  if ok then pure () else throw (.invalid path keyword reason)

mutual
/-- Load the schema at `path` under base URI `base`; `root` is whether it is a resource root. A
schema object with `$id` is a resource root, and its `$id` is the base of its keywords. -/
def schema (ctx : Ctx) (base path : String) (root : Bool) : Json → Except Error Schema
  | .bool b => pure (.bool b)
  | .object ms =>
    let b := baseOf base ms
    let ctx := if (idOf? ms).isSome then dyn.enter ctx b else ctx
    Schema.obj <$> keywords ctx b path (root || (idOf? ms).isSome) ms
  | _ => throw (.invalid path "" "a schema is an object or a boolean")

def keywords (ctx : Ctx) (base path : String) (root : Bool) :
    List (String × Json) → Except Error (List Keyword)
  | [] => pure []
  | m :: rest => return (← keyword ctx base path root m) ++ (← keywords ctx base path root rest)

/-- Load one member `k : v` of the schema object at `path`, whose base URI is `base`, reached in
dynamic context `ctx`. -/
def keyword (ctx : Ctx) (base path : String) (root : Bool) :
    String × Json → Except Error (List Keyword)
  | (k, v) =>
    let here := child path k
    let bad {α : Type} (reason : String) : Except Error α := throw (.invalid here k reason)
    -- core
    if k == "$schema" then
      match v with
      | .string s =>
        if !root then bad "$schema below a resource root"
        else if s == metaSchema then pure [] else throw (.unsupported here k)
      | _ => bad "not a string"
    else if k == "$id" then
      match v with
      | .string s =>
        if (s.toList.dropWhile (· ≠ '#')).length ≤ 1 then pure []
        else bad "a non-empty fragment"
      | _ => bad "not a string"
    else if k == "$anchor" || k == "$dynamicAnchor" then
      match v with
      | .string a => if anchorName a then pure [] else bad "not a plain-name anchor"
      | _ => bad "not a string"
    else if k == "$ref" then
      match v with
      | .string r =>
        match refKey? base r with
        | some key => pure [.ref (dyn.name ctx false key)]
        | none => bad "a malformed percent-encoding"
      | _ => bad "not a string"
    else if k == "$dynamicRef" then
      match v with
      | .string r =>
        match refKey? base r with
        | some key => pure [.ref (dyn.name ctx true key)]
        | none => bad "a malformed percent-encoding"
      | _ => bad "not a string"
    else if k == "$defs" then
      match v with
      | .object ms => do let _ ← named ctx base here ms; pure []
      | _ => bad "not an object"
    -- applicators
    else if k == "allOf" || k == "anyOf" || k == "oneOf" || k == "prefixItems" then
      match v with
      | .array xs =>
        if xs.isEmpty then bad "an empty array"
        else do
          let ss ← items ctx base here 0 xs
          pure [if k == "allOf" then .allOf ss else if k == "anyOf" then .anyOf ss
            else if k == "oneOf" then .oneOf ss else .prefixItems ss]
      | _ => bad "not an array of schemas"
    else if k == "not" then (fun s => [.not s]) <$> schema ctx base here false v
    else if k == "if" then (fun s => [.ifSchema s]) <$> schema ctx base here false v
    else if k == "then" then (fun s => [.thenSchema s]) <$> schema ctx base here false v
    else if k == "else" then (fun s => [.elseSchema s]) <$> schema ctx base here false v
    else if k == "items" then (fun s => [.items s]) <$> schema ctx base here false v
    else if k == "contains" then (fun s => [.contains s]) <$> schema ctx base here false v
    else if k == "additionalProperties" then
      (fun s => [.additionalProperties s]) <$> schema ctx base here false v
    else if k == "propertyNames" then (fun s => [.propertyNames s]) <$> schema ctx base here false v
    else if k == "unevaluatedItems" then (fun s => [.unevaluatedItems s]) <$> schema ctx base here false v
    else if k == "unevaluatedProperties" then
      (fun s => [.unevaluatedProperties s]) <$> schema ctx base here false v
    else if k == "contentSchema" then do let _ ← schema ctx base here false v; pure [.annotation k v]
    else if k == "properties" || k == "patternProperties" || k == "dependentSchemas" then
      match v with
      | .object ms => do
        let ps ← named ctx base here ms
        pure [if k == "properties" then .properties ps
          else if k == "patternProperties" then .patternProperties ps else .dependentSchemas ps]
      | _ => bad "not an object of schemas"
    -- validation
    else if k == "type" then
      let known := jsonTypes ++ o.extraTypes
      match v with
      | .string t => if known.contains t then pure [.type [t]] else bad "an unknown type name"
      | _ => match uniqueStrings? v with
        | some ts =>
          if !ts.isEmpty && ts.all known.contains then pure [.type ts]
          else bad "not a non-empty array of unique known type names"
        | none => bad "not a type name or an array of unique type names"
    else if k == "enum" then
      match v with
      | .array xs => pure [.enum xs]
      | _ => bad "not an array"
    else if k == "const" then pure [.const v]
    else if k == "multipleOf" || k == "maximum" || k == "exclusiveMaximum" || k == "minimum" ||
        k == "exclusiveMinimum" then
      match v with
      | .number q =>
        if k == "multipleOf" then
          if decide (0 < q) then pure [.multipleOf q] else bad "not greater than 0"
        else pure [if k == "maximum" then .maximum q
          else if k == "exclusiveMaximum" then .exclusiveMaximum q
          else if k == "minimum" then .minimum q else .exclusiveMinimum q]
      | _ => bad "not a number"
    else if ["maxLength", "minLength", "maxItems", "minItems", "maxContains", "minContains",
        "maxProperties", "minProperties"].contains k then
      match natValue? v with
      | some n => pure [if k == "maxLength" then .maxLength n
          else if k == "minLength" then .minLength n
          else if k == "maxItems" then .maxItems n else if k == "minItems" then .minItems n
          else if k == "maxContains" then .maxContains n
          else if k == "minContains" then .minContains n
          else if k == "maxProperties" then .maxProperties n else .minProperties n]
      | none => bad "not a non-negative integer"
    else if k == "pattern" then
      match v with
      | .string r => pure [.pattern r]
      | _ => bad "not a string"
    else if k == "uniqueItems" then
      match v with
      | .bool b => pure [.uniqueItems b]
      | _ => bad "not a boolean"
    else if k == "required" then
      match uniqueStrings? v with
      | some ns => pure [.required ns]
      | none => bad "not an array of unique strings"
    else if k == "dependentRequired" then
      match v with
      | .object ms =>
        match ms.mapM fun m => (uniqueStrings? m.2).map (m.1, ·) with
        | some ds => pure [.dependentRequired ds]
        | none => bad "a value is not an array of unique strings"
      | _ => bad "not an object"
    -- annotations
    else if k == "default" then pure [.annotation k v]
    else if k == "examples" then
      match v with
      | .array _ => pure [.annotation k v]
      | _ => bad "not an array"
    else if stringAnnotations.contains k then
      match v with
      | .string _ => pure [.annotation k v]
      | _ => bad "not a string"
    else if boolAnnotations.contains k then
      match v with
      | .bool _ => pure [.annotation k v]
      | _ => bad "not a boolean"
    else if unsupportedKeywords.contains k then throw (.unsupported here k)
    else match o.unknown with
      | .annotate => pure [.annotation k v]
      | .reject => throw (.unknownKeyword here k)

def items (ctx : Ctx) (base path : String) : Nat → List Json → Except Error (List Schema)
  | _, [] => pure []
  | i, x :: xs =>
    return (← schema ctx base (child path (decimal i)) false x) ::
      (← items ctx base path (i + 1) xs)

def named (ctx : Ctx) (base path : String) :
    List (String × Json) → Except Error (List (String × Schema))
  | [] => pure []
  | (k, x) :: ms =>
    return (k, ← schema ctx base (child path k) false x) :: (← named ctx base path ms)
end

end

/-! ## References -/

mutual
/-- The references of a schema, in document order. -/
def schemaRefs : Schema → List String
  | .bool _ => []
  | .obj ks => keywordRefs ks

def keywordRefs : List Keyword → List String
  | [] => []
  | k :: ks => kwRefs k ++ keywordRefs ks

def kwRefs : Keyword → List String
  | .ref p => [p]
  | .allOf ss | .anyOf ss | .oneOf ss | .prefixItems ss => listRefs ss
  | .not s | .ifSchema s | .thenSchema s | .elseSchema s | .items s | .contains s
  | .additionalProperties s | .propertyNames s => schemaRefs s
  | .dependentSchemas ps | .properties ps | .patternProperties ps => namedRefs ps
  | _ => []

def listRefs : List Schema → List String
  | [] => []
  | s :: ss => schemaRefs s ++ listRefs ss

def namedRefs : List (String × Schema) → List String
  | [] => []
  | (_, s) :: ps => schemaRefs s ++ namedRefs ps
end

/-- Every reference of the document names an entry of `defs`. -/
def _root_.Silmaril.Formats.JsonSchema.Document.closed (doc : Document) : Bool :=
  (schemaRefs doc.root ++ doc.defs.flatMap (schemaRefs ·.2)).all fun p => doc.defs.any (·.1 == p)

def Json.size : Json → Nat
  | .array xs => sizeItems xs + 1
  | .object ms => sizeMembers ms + 1
  | _ => 1
where
  sizeItems : List Json → Nat
    | [] => 0
    | x :: xs => Json.size x + sizeItems xs
  sizeMembers : List (String × Json) → Nat
    | [] => 0
    | (_, x) :: ms => Json.size x + sizeMembers ms

/-- Where errors in document `doc` are reported: the main document by JSON Pointer, others by
retrieval URI and fragment. -/
def pathOf (docs : List (String × Json)) (loc : Loc) : String :=
  if loc.1 == 0 then loc.2 else ((docs[loc.1]?).map (·.1)).getD "" ++ "#" ++ loc.2

/-- The location and value named by a reference key (`refKey?`). -/
def target? (docs : List (String × Json)) (reg : Registry) (key : String) :
    Except Error (Loc × Json) :=
  let (res, frag) := Uri.splitFirst '#' key.toList
  let res := String.ofList res
  let frag := frag.getD []
  match reg.resources.lookup res with
  | none => throw (.unresolvedResource res)
  | some (doc, root) =>
    let loc : Option Loc := match frag with
      | [] => some (doc, root)
      | '/' :: _ => some (doc, root ++ String.ofList frag)
      | _ => reg.anchors.lookup key
    match loc with
    | none => throw (.badReference key)
    | some loc =>
      match ((docs[loc.1]?).map (·.2)).bind fun j => (tokens? loc.2).bind (resolve? j) with
      | none => throw (.badReference key)
      | some j => pure (loc, j)

/-- Load the target of every reference reachable from `pending`, `fuel` steps at most. -/
def closeRefs (o : Options) (dyn : Dyn) (docs : List (String × Json)) (reg : Registry) :
    Nat → List (String × Schema) → List String → Except Error (List (String × Schema))
  | _, defs, [] => pure defs
  | 0, _, p :: _ => throw (.badReference p)
  | n + 1, defs, p :: ps =>
    if defs.any (·.1 == p) then closeRefs o dyn docs reg n defs ps
    else do
      let (ctx, dynamic, key) := dyn.decode p
      let (loc, j) ← target? docs reg (dyn.resolve ctx dynamic key)
      let base := (baseAt reg loc).getD key
      let s ← schema o dyn (dyn.enter ctx base) base (pathOf docs loc) (loc.2 == "") j
      closeRefs o dyn docs reg n (defs ++ [(p, s)]) (schemaRefs s ++ ps)

/-- Register and walk documents `docs`, numbered from `i`. -/
def collectDocs : Nat → List (String × Json) → Registry
  | _, [] => {}
  | i, (u, j) :: rest =>
    let here : Registry := ⟨[(u, (i, ""))], [], [], [], []⟩
    (here.append (collect i u "" j)).append (collectDocs (i + 1) rest)

/-- The root schema and the loaded reference targets of document `v` with retrieval URI `base`
and external documents `externals`. -/
def loadParts (o : Options) (base : String) (externals : List (String × Json)) (v : Json) :
    Except Error (List (String × Schema) × Schema) := do
  let norm (u : String) : String := (Uri.parse u).withoutFragment.render
  let docs := (norm base, v) :: externals.map fun e => (norm e.1, e.2)
  for (i, d) in (List.range docs.length).zip docs do
    if let some (path, name) := duplicate? (if i == 0 then "" else d.1 ++ "#") d.2 then
      throw (.duplicateName path name)
  let reg := collectDocs 0 docs
  if let some u := conflict? reg.resources then throw (.duplicateIdentifier u)
  if let some u := conflict? reg.anchors then throw (.duplicateIdentifier u)
  let dyn := Dyn.ofRegistry reg
  let root ← schema o dyn (dyn.enter dyn.empty (norm base)) (norm base) "" true v
  let n := (docs.map fun d => Json.size d.2).sum
  let contexts := (reg.resources.length + 1) ^ dyn.names.length
  let defs ← closeRefs o dyn docs reg ((n * n + n + 1) * contexts) [] (schemaRefs root)
  pure (defs, root)

/-- A document whose references all resolve, or an error. -/
def closedDocument (defs : List (String × Schema)) (root : Schema) : Except Error Document :=
  let doc : Document := ⟨defs, root⟩
  if doc.closed then pure doc else throw (.badReference "")

/-- Load the schema document `v` with retrieval URI `base`, together with external documents
`externals` (retrieval URI ↦ JSON) that references may name. Nothing is retrieved: a reference to
any other resource is `unresolvedResource`. -/
def loadWith (o : Options) (base : String) (externals : List (String × Json)) (v : Json) :
    Except Error Document :=
  (loadParts o base externals v).bind fun p => closedDocument p.1 p.2

/-- Load a schema document with the default base URI and no external documents. -/
def loadJson (o : Options) (v : Json) : Except Error Document := loadWith o defaultBase [] v

/-- Read RFC 8259 bytes as a JSON value with code-point strings. -/
def readJson (bytes : Bytes) : Except String Json :=
  match JsonWire.parse? bytes with
  | none => throw "not an RFC 8259 JSON text"
  | some ast => match Dasl.ofJsonWire? ast with
    | none => throw "a string with an unpaired surrogate"
    | some v => pure v

/-- Load a schema document from RFC 8259 bytes. -/
def loadBytes (o : Options) (bytes : Bytes) : Except Error Document := do
  loadJson o (← readJson bytes |>.mapError .notJson)

/-- Load schema bytes with retrieval URI `base` and external documents given as bytes. -/
def loadBytesWith (o : Options) (base : String) (externals : List (String × Bytes))
    (bytes : Bytes) : Except Error Document := do
  let ext ← externals.mapM fun e => (e.1, ·) <$> (readJson e.2 |>.mapError .notJson)
  loadWith o base ext (← readJson bytes |>.mapError .notJson)

/-! ## Entrypoints -/

inductive Outcome where
  | valid | invalid
  /-- Not decided within the fuel, or a pattern is outside the regex oracle's fragment. -/
  | undecided
  deriving DecidableEq, Repr

def Outcome.ofOption : Option Bool → Outcome
  | some true => .valid
  | some false => .invalid
  | none => .undecided

/-- The result of validating bytes: a schema error, a malformed instance, or an outcome. -/
inductive Report where
  | schemaError (error : Error)
  | instanceMalformed (reason : String)
  | outcome (result : Outcome)
  deriving DecidableEq, Repr

/-- Validate an instance against a loaded document, in the annotated semantics
(`Annotation.validateA`), which also decides `unevaluatedItems` and `unevaluatedProperties`. -/
def check {L : Type} [DecidableEq L] (D : Dialect L) (doc : Document) (fuel : Nat)
    (v : Inst L) : Outcome :=
  .ofOption (Annotation.validateA D doc fuel v)

/-- Validate a JSON instance; repeated member names make it malformed. -/
def checkJson (D : Dialect Empty) (doc : Document) (fuel : Nat) (v : Json) : Report :=
  match duplicate? "" v with
  | some (path, name) => .instanceMalformed s!"repeated member name {name} at {path}"
  | none => .outcome (check D doc fuel v)

/-- Validate JSON instance bytes against JSON schema bytes with retrieval URI `base` and
external documents `externals`. -/
def validateJsonTextWith (o : Options) (regex : String → String → Option Bool) (fuel : Nat)
    (base : String) (externals : List (String × Bytes)) (schemaBytes instanceBytes : Bytes) :
    Report :=
  match loadBytesWith o base externals schemaBytes with
  | .error e => .schemaError e
  | .ok doc => match readJson instanceBytes with
    | .error reason => .instanceMalformed reason
    | .ok v => checkJson (Dialect.json regex) doc fuel v

/-- Validate JSON instance bytes against JSON schema bytes. -/
def validateJsonText (o : Options) (regex : String → String → Option Bool) (fuel : Nat)
    (schemaBytes instanceBytes : Bytes) : Report :=
  match loadBytes o schemaBytes with
  | .error e => .schemaError e
  | .ok doc => match readJson instanceBytes with
    | .error reason => .instanceMalformed reason
    | .ok v => checkJson (Dialect.json regex) doc fuel v

/-- Validate DRISL instance bytes (CID profile `profile`) against JSON schema bytes in the DASL
dialect. DRISL's reader has already rejected repeated names and non-canonical encodings. -/
def validateDrisl (profile : Cbor.Drisl.CidProfile) (regex : String → String → Option Bool)
    (fuel : Nat) (schemaBytes : Bytes) (instanceBytes : List UInt8) : Report :=
  match loadBytes .dasl schemaBytes with
  | .error e => .schemaError e
  | .ok doc =>
    match (Cbor.Drisl.parseCbor? Cbor.Drisl.drislCbor (Cbor.Drisl.Cid.codec profile)
        instanceBytes).bind Dasl.ofDrisl? with
    | none => .instanceMalformed "not deterministic DRISL with this CID profile"
    | some v => .outcome (check (Dasl.dialect regex) doc fuel v)

end Silmaril.Formats.JsonSchema.Load
