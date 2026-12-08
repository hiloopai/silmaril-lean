module

/-!
# JSON Schema 2020-12: an assertion slice over JSON and DASL instances

The pinned source is JSON Schema **draft 2020-12**: `draft-bhutton-json-schema-01` (Core) and
`draft-bhutton-json-schema-validation-01` (Validation), both dated 2022-06-10
(`json-schema-core`, `json-schema-validation` in `references.bib`). Only the 2020-12 default
dialect is modelled; a `$schema` naming any other dialect is outside this module.

**Instances** (Core §4.2.1) are `Inst Leaf`. The six JSON types are fixed; numbers are their
mathematical value in `Rat` (Core §4.2.2: `1` and `1.0` are equal, and `integer` means "zero
fractional part", Validation §6.1.1). `Leaf` adds atoms outside the six types, the superset data
model of Core §4.2.3. JSON uses `Leaf := Empty`; DASL adds bytes and CID links
(`JsonSchema.Dasl`). Objects are member lists. Core §4.2.1 leaves duplicate names undefined;
`Inst.beqv` and member lookup are the specified ones only on objects with unique names, which
DRISL guarantees and JSON callers must check.

**Schemas** are JSON documents (Core §4.3), so their literals (`enum`, `const`, annotation values)
are JSON values `Json := Inst Empty`; one schema value is interpreted over any `Leaf`. Core §4.2.3
also allows schemas written in the superset (a `const` link, say); that is not modelled. A
`Dialect` fixes the two parameters the specification delegates elsewhere: which type names a
leaf satisfies (none for JSON), and an ECMA-262 regular-expression oracle that may answer
`none` for patterns outside the fragment it implements.

**Semantics.** Every keyword compiles to a `Plan`: a list of (subschema, subinstance) queries and
a pure verdict over their answers. `eval` is the Kleene iteration of one `stepWith` with explicit
fuel: `none` means "not decided within this fuel" (or an unresolved `$ref`, or an unsupported
pattern), `some b` is the verdict. `Decides` and `Valid` quantify over fuel. Evaluation
short-circuits (`Verdict.early`): a keyword is decided once every completion of its unknown
answers gives the same verdict, so an untaken `else`, an `anyOf` branch after a witness, or a
conjunct after a failing one is never needed. The eager `evalStrict` answers every query; `eval`
decides everything it decides, with the same verdict (`Thms.evalStrict_le_eval`), and an early
verdict is the verdict of every completion (`Thms.early_sound`). Core §9.4.1 leaves infinitely
recursive schemas undefined; a verdict that depends on one stays undecided.

## Coverage of the 2020-12 assertion keywords

Implemented (each by `plan`):
* Validation §6.1 `type` (incl. `integer`), `enum`, `const`;
  §6.2 `multipleOf`, `maximum`, `exclusiveMaximum`, `minimum`, `exclusiveMinimum`;
  §6.3 `maxLength`, `minLength` (Unicode code points), `pattern` (through the dialect oracle);
  §6.4 `maxItems`, `minItems`, `uniqueItems`, `maxContains`, `minContains`;
  §6.5 `maxProperties`, `minProperties`, `required`, `dependentRequired`.
* Core §10.2 `allOf`, `anyOf`, `oneOf`, `not`, `if`/`then`/`else`, `dependentSchemas`;
  §10.3 `prefixItems`, `items`, `contains`, `properties`, `patternProperties`,
  `additionalProperties`, `propertyNames`; boolean schemas (§4.3.2).
* Core §8.2.3.1 `$ref` as a lookup of a named target in `Document.defs`. `Load` resolves each
  reference against its base URI (resources from `$id`, anchors from `$anchor` and
  `$dynamicAnchor`, JSON Pointer fragments, given external documents) and names the target by
  its absolute URI and fragment.
* Every annotation-only keyword (`title`, `description`, `default`, `deprecated`, `readOnly`,
  `writeOnly`, `examples`, `$comment`, `format` under the default format-annotation vocabulary
  (Validation §7.2.1), `contentEncoding`, `contentMediaType`, `contentSchema`) and every unknown
  keyword (Core §4.3.1) is `annotation`, which asserts nothing.

`unevaluatedItems` and `unevaluatedProperties` (Core §11) need annotation results. `eval` leaves
them undecided wherever they apply, so it never gives a wrong verdict for them. The annotated
evaluator `Annotation.evalA` decides them and extends `eval` (`Annotation.Thms.eval_le_evalA`).

`$dynamicRef` is resolved by `Load`, which specialises reference targets to the dynamic context
they are reached in (`Load.Dyn`); evaluation only follows the resulting static references.

Not implemented: retrieval of resources not given to `Load`, `$vocabulary` processing, the format-assertion vocabulary, and output formats (Core §12). ECMA-262 regular
expressions are a parameter, not a model. `Load` rejects documents that use any of these,
instead of treating them as unknown keywords.
-/

@[expose] public section

namespace Silmaril.Formats.JsonSchema

/-- A JSON Schema instance, with extra atoms `Leaf` (`Empty` for JSON). -/
inductive Inst (Leaf : Type) where
  | null
  | bool (value : Bool)
  | number (value : Rat)
  | string (value : String)
  | array (items : List (Inst Leaf))
  | object (members : List (String × Inst Leaf))
  | leaf (value : Leaf)

/-- JSON values: instances with no extra atoms. Schema literals are JSON values. -/
abbrev Json := Inst Empty

namespace Inst

variable {A B : Type}

mutual
/-- Change the extra atoms. -/
def map (f : A → B) : Inst A → Inst B
  | .null => .null
  | .bool b => .bool b
  | .number q => .number q
  | .string s => .string s
  | .array xs => .array (mapItems f xs)
  | .object ms => .object (mapMembers f ms)
  | .leaf x => .leaf (f x)

def mapItems (f : A → B) : List (Inst A) → List (Inst B)
  | [] => []
  | x :: xs => map f x :: mapItems f xs

def mapMembers (f : A → B) : List (String × Inst A) → List (String × Inst B)
  | [] => []
  | (k, x) :: ms => (k, map f x) :: mapMembers f ms
end

/-- A JSON value as an instance over any atoms. -/
def ofJson (v : Json) : Inst A := v.map Empty.elim

/-- The first member named `k`. -/
def lookup (ms : List (String × Inst A)) (k : String) : Option (Inst A) :=
  (ms.find? (·.1 == k)).map (·.2)

def hasKey (ms : List (String × Inst A)) (k : String) : Bool := ms.any (·.1 == k)

variable [DecidableEq A]

mutual
/-- Instance equality (Core §4.2.2): same type; numbers by value; strings by code points;
arrays pointwise; objects with the same names and equal values, in any order. This decides
that relation on objects with unique names. -/
def beqv : Inst A → Inst A → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .number a, .number b => a == b
  | .string a, .string b => a == b
  | .array xs, .array ys => beqvItems xs ys
  | .object ms, .object ns => membersIn ms ns && ns.all (fun n => hasKey ms n.1) &&
      ms.length == ns.length
  | .leaf a, .leaf b => decide (a = b)
  | _, _ => false

def beqvItems : List (Inst A) → List (Inst A) → Bool
  | [], [] => true
  | x :: xs, y :: ys => beqv x y && beqvItems xs ys
  | _, _ => false

/-- Every member of the first list has an equal-valued member of the same name in `ns`. -/
def membersIn : List (String × Inst A) → List (String × Inst A) → Bool
  | [], _ => true
  | (k, x) :: ms, ns => ns.any (fun n => n.1 == k && beqv x n.2) && membersIn ms ns
end

/-- No two items are equal (Validation §6.4.3). -/
def distinct : List (Inst A) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !beqv x y) && distinct xs

end Inst

mutual
/-- A JSON Schema (Core §4.3): a boolean schema or a keyword list. Keyword names are unique in
a schema object, so the first keyword of each kind is the one its siblings consult. -/
inductive Schema where
  | bool (value : Bool)
  | obj (keywords : List Keyword)

/-- The keywords of the 2020-12 default dialect that this module implements. -/
inductive Keyword where
  | type (names : List String)
  | enum (values : List Json)
  | const (value : Json)
  | multipleOf (divisor : Rat)
  | maximum (bound : Rat)
  | exclusiveMaximum (bound : Rat)
  | minimum (bound : Rat)
  | exclusiveMinimum (bound : Rat)
  | maxLength (n : Nat)
  | minLength (n : Nat)
  | pattern (regex : String)
  | maxItems (n : Nat)
  | minItems (n : Nat)
  | uniqueItems (enabled : Bool)
  | maxContains (n : Nat)
  | minContains (n : Nat)
  | maxProperties (n : Nat)
  | minProperties (n : Nat)
  | required (names : List String)
  | dependentRequired (dependencies : List (String × List String))
  | allOf (schemas : List Schema)
  | anyOf (schemas : List Schema)
  | oneOf (schemas : List Schema)
  | not (schema : Schema)
  | ifSchema (schema : Schema)
  | thenSchema (schema : Schema)
  | elseSchema (schema : Schema)
  | dependentSchemas (dependencies : List (String × Schema))
  | prefixItems (schemas : List Schema)
  | items (schema : Schema)
  | contains (schema : Schema)
  | properties (schemas : List (String × Schema))
  | patternProperties (schemas : List (String × Schema))
  | additionalProperties (schema : Schema)
  | propertyNames (schema : Schema)
  /-- Core §11.2; it needs annotation results, which only `Annotation.evalA` computes. -/
  | unevaluatedItems (schema : Schema)
  /-- Core §11.3; it needs annotation results, which only `Annotation.evalA` computes. -/
  | unevaluatedProperties (schema : Schema)
  /-- `$ref` to the target `name` of `Document.defs` (for loaded documents, a decoded JSON
  Pointer such as `/$defs/a` or `""` for the root). -/
  | ref (name : String)
  /-- Any annotation-only or unknown keyword. -/
  | annotation (name : String) (value : Json)
end

/-- The schema that only refers to the target `name`. -/
def Schema.ref (name : String) : Schema := .obj [.ref name]

/-- A schema resource: its root schema and the named targets of its references. -/
structure Document where
  defs : List (String × Schema)
  root : Schema

/-- What the specification leaves to the data model and to ECMA-262. -/
structure Dialect (Leaf : Type) where
  /-- Type names (for `type`) that a leaf satisfies. JSON leaves satisfy none. -/
  leafTypes : Leaf → List String
  /-- `regex p s`: does ECMA-262 pattern `p` match somewhere in `s` (Core §6.4)?
  `none` marks a pattern outside the implemented fragment. -/
  regex : String → String → Option Bool

/-- How a keyword's verdict depends on the answers to its queries. -/
inductive Verdict where
  /-- Every answer is `true`: `allOf` and the applicators over child instances. -/
  | all
  /-- The number of `true` answers lies in `[lo, hi]` (`hi = none`: no upper bound). This is
  `anyOf` (`[1, ∞)`), `oneOf` (`[1, 1]`), `not` (`[0, 0]`), `contains`
  (`[minContains, maxContains]`) and a constant (no queries: `[0, ∞)` or `[1, ∞)`). -/
  | count (lo : Nat) (hi : Option Nat)
  /-- `if`/`then`/`else` on answers `[c, t, e]`: `t` if `c`, otherwise `e`. -/
  | cond
  deriving DecidableEq

/-- The verdict when every query is answered. -/
def Verdict.total : Verdict → List Bool → Bool
  | .all, bs => decide (bs.length ≤ bs.count true)
  | .count lo hi, bs => decide (lo ≤ bs.count true) && hi.all (bs.count true ≤ ·)
  | .cond, [c, t, e] => if c then t else e
  | .cond, _ => false

/-- `bs` completes the partial answers `xs`: it agrees with every known answer. -/
inductive Verdict.Completes : List (Option Bool) → List Bool → Prop
  | nil : Completes [] []
  | known {b xs bs} : Completes xs bs → Completes (some b :: xs) (b :: bs)
  | unknown {b xs bs} : Completes xs bs → Completes (none :: xs) (b :: bs)

/-- Strict reading: undecided unless every answer is known. -/
def Verdict.strict (v : Verdict) (xs : List (Option Bool)) : Option Bool :=
  (xs.mapM id).map v.total

/-- A count verdict with `t` known `true` answers and `u` unknown ones: every completion has
between `t` and `t + u` true answers. -/
def Verdict.countEarly (lo : Nat) (hi : Option Nat) (t u : Nat) : Option Bool :=
  if hi.any (· < t) || decide (t + u < lo) then some false
  else if decide (lo ≤ t) && hi.all (t + u ≤ ·) then some true
  else none

/-- Short-circuit reading: decide as soon as every completion of the unknown answers gives the
same verdict. A `cond` needs only its condition and the branch it selects. -/
def Verdict.early : Verdict → List (Option Bool) → Option Bool
  | .all, xs => countEarly xs.length none (xs.count (some true)) (xs.count none)
  | .count lo hi, xs => countEarly lo hi (xs.count (some true)) (xs.count none)
  | .cond, [c, t, e] => c.bind fun c => if c then t else e
  | .cond, _ => some false

/-- A keyword's subschema queries and the verdict over their answers, in query order. -/
structure Plan (Leaf : Type) where
  queries : List (Schema × Inst Leaf)
  verdict : Verdict

namespace Plan
variable {L : Type}
def const (b : Bool) : Plan L := ⟨[], .count (!b).toNat none⟩
def all (queries : List (Schema × Inst L)) : Plan L := ⟨queries, .all⟩
end Plan

section Siblings
variable (ks : List Keyword)
def siblingProperties : List (String × Schema) :=
  (ks.findSome? fun | .properties ps => some ps | _ => none).getD []
def siblingPatterns : List (String × Schema) :=
  (ks.findSome? fun | .patternProperties ps => some ps | _ => none).getD []
def siblingPrefix : Nat :=
  (ks.findSome? fun | .prefixItems ss => some ss.length | _ => none).getD 0
def siblingMinContains : Nat :=
  (ks.findSome? fun | .minContains n => some n | _ => none).getD 1
def siblingMaxContains : Option Nat := ks.findSome? fun | .maxContains n => some n | _ => none
def siblingThen : Option Schema := ks.findSome? fun | .thenSchema s => some s | _ => none
def siblingElse : Option Schema := ks.findSome? fun | .elseSchema s => some s | _ => none
end Siblings

variable {L : Type}

/-- The type names an instance satisfies (Validation §6.1.1). -/
def Inst.hasType (D : Dialect L) : Inst L → String → Bool
  | .null, t => t == "null"
  | .bool _, t => t == "boolean"
  | .number q, t => t == "number" || (t == "integer" && q.den == 1)
  | .string _, t => t == "string"
  | .array _, t => t == "array"
  | .object _, t => t == "object"
  | .leaf x, t => (D.leafTypes x).contains t

/-- Does some pattern of `patterns` match the name `k`? -/
def patternHit (D : Dialect L) (patterns : List (String × Schema)) (k : String) : Option Bool :=
  (patterns.mapM fun p => D.regex p.1 k).map (·.any id)

/-- The subschemas of `patterns` whose pattern matches member `m`'s name, each with `m`'s value. -/
def memberPatternQueries (D : Dialect L) (patterns : List (String × Schema))
    (m : String × Inst L) : Option (List (Schema × Inst L)) :=
  (patterns.mapM fun p => (D.regex p.1 m.1).map fun hit => if hit then [(p.2, m.2)] else []).map
    List.flatten

/-- `patternProperties` (Core §10.3.2.2): each member, against each pattern matching its name. -/
def patternQueries (D : Dialect L) (patterns : List (String × Schema))
    (ms : List (String × Inst L)) : Option (List (Schema × Inst L)) :=
  (ms.mapM (memberPatternQueries D patterns)).map List.flatten

/-- `[(s, m.2)]` unless `m`'s name is in `props` or matches a pattern of `patterns`. -/
def memberAdditional (D : Dialect L) (props patterns : List (String × Schema)) (s : Schema)
    (m : String × Inst L) : Option (List (Schema × Inst L)) :=
  (patternHit D patterns m.1).map fun hit =>
    if hit || props.any (·.1 == m.1) then [] else [(s, m.2)]

/-- `additionalProperties` (Core §10.3.2.3): members matched neither by name in `properties`
nor by a pattern in `patternProperties`. -/
def additionalQueries (D : Dialect L) (props patterns : List (String × Schema)) (s : Schema)
    (ms : List (String × Inst L)) : Option (List (Schema × Inst L)) :=
  (ms.mapM (memberAdditional D props patterns s)).map List.flatten

section
variable [DecidableEq L]

/-- The meaning of one keyword of the schema object `siblings` on instance `v`.
Keywords that do not apply to the instance's type succeed (Validation §6, Core §10). -/
def plan (D : Dialect L) (defs : List (String × Schema)) (siblings : List Keyword) :
    Keyword → Inst L → Option (Plan L)
  | .type names, v => some (.const (names.any (v.hasType D)))
  | .enum values, v => some (.const (values.any fun c => v.beqv (.ofJson c)))
  | .const c, v => some (.const (v.beqv (.ofJson c)))
  | .multipleOf d, .number q => some (.const ((q / d).den == 1))
  | .maximum b, .number q => some (.const (decide (q ≤ b)))
  | .exclusiveMaximum b, .number q => some (.const (decide (q < b)))
  | .minimum b, .number q => some (.const (decide (b ≤ q)))
  | .exclusiveMinimum b, .number q => some (.const (decide (b < q)))
  | .maxLength n, .string s => some (.const (decide (s.length ≤ n)))
  | .minLength n, .string s => some (.const (decide (n ≤ s.length)))
  | .pattern r, .string s => (D.regex r s).map .const
  | .maxItems n, .array xs => some (.const (decide (xs.length ≤ n)))
  | .minItems n, .array xs => some (.const (decide (n ≤ xs.length)))
  | .uniqueItems e, .array xs => some (.const (!e || Inst.distinct xs))
  | .maxProperties n, .object ms => some (.const (decide (ms.length ≤ n)))
  | .minProperties n, .object ms => some (.const (decide (n ≤ ms.length)))
  | .required names, .object ms => some (.const (names.all fun n => Inst.hasKey ms n))
  | .dependentRequired deps, .object ms =>
      some (.const (deps.all fun d => !Inst.hasKey ms d.1 || d.2.all fun n => Inst.hasKey ms n))
  | .allOf ss, v => some (.all (ss.map (·, v)))
  | .anyOf ss, v => some ⟨ss.map (·, v), .count 1 none⟩
  | .oneOf ss, v => some ⟨ss.map (·, v), .count 1 (some 1)⟩
  | .not s, v => some ⟨[(s, v)], .count 0 (some 0)⟩
  | .ifSchema s, v =>
      if (siblingThen siblings).isNone && (siblingElse siblings).isNone then some (.const true)
      else some ⟨[(s, v), ((siblingThen siblings).getD (.bool true), v),
          ((siblingElse siblings).getD (.bool true), v)], .cond⟩
  | .dependentSchemas deps, .object ms =>
      some (.all ((deps.filter fun d => Inst.hasKey ms d.1).map (·.2, .object ms)))
  | .prefixItems ss, .array xs => some (.all (ss.zip xs))
  | .items s, .array xs => some (.all ((xs.drop (siblingPrefix siblings)).map (s, ·)))
  | .contains s, .array xs =>
      some ⟨xs.map (s, ·), .count (siblingMinContains siblings) (siblingMaxContains siblings)⟩
  | .properties ps, .object ms =>
      some (.all (ps.filterMap fun p => (Inst.lookup ms p.1).map (p.2, ·)))
  | .patternProperties ps, .object ms => (patternQueries D ps ms).map .all
  | .additionalProperties s, .object ms =>
      (additionalQueries D (siblingProperties siblings) (siblingPatterns siblings) s ms).map .all
  | .propertyNames s, .object ms => some (.all (ms.map fun m => (s, .string m.1)))
  | .ref name, v => (defs.lookup name).map fun s => .all [(s, v)]
  -- Without annotation results these keywords are undecided where they apply (`Annotation`).
  | .unevaluatedItems _, .array _ => none
  | .unevaluatedProperties _, .object _ => none
  | _, _ => some (.const true)

/-- A reading of verdicts on partially known answers (`Verdict.early` or `Verdict.strict`). -/
abbrev Combine := Verdict → List (Option Bool) → Option Bool

/-- Answer a plan's queries with `answer` and combine the answers. -/
def Plan.runWith (c : Combine) (answer : Schema → Inst L → Option Bool) (p : Plan L) :
    Option Bool :=
  c p.verdict (p.queries.map fun q => answer q.1 q.2)

/-- One unfolding: a schema object is the conjunction of its keywords. A keyword whose plan is
`none` (unresolved `$ref`, unsupported pattern) is an unknown conjunct. -/
def stepWith (c : Combine) (D : Dialect L) (doc : Document)
    (answer : Schema → Inst L → Option Bool) : Schema → Inst L → Option Bool
  | .bool b, _ => some b
  | .obj ks, v =>
    c .all (ks.map fun k => (plan D doc.defs ks k v).bind (Plan.runWith c answer))

/-- `n` unfoldings of `stepWith c`; with no fuel nothing is decided. -/
def evalWith (c : Combine) (D : Dialect L) (doc : Document) :
    Nat → Schema → Inst L → Option Bool
  | 0 => fun _ _ => none
  | n + 1 => stepWith c D doc (evalWith c D doc n)

/-- The semantics: short-circuit evaluation. -/
def eval (D : Dialect L) (doc : Document) : Nat → Schema → Inst L → Option Bool :=
  evalWith Verdict.early D doc

/-- The eager reference evaluation: every query of every keyword is answered, so for example an
untaken `else` that recurses forever leaves the verdict undecided. `eval` extends it
(`Thms.evalStrict_le_eval`). -/
def evalStrict (D : Dialect L) (doc : Document) : Nat → Schema → Inst L → Option Bool :=
  evalWith Verdict.strict D doc

/-- Some fuel decides schema `s` on instance `v` with verdict `b`. -/
def Decides (D : Dialect L) (doc : Document) (s : Schema) (v : Inst L) (b : Bool) : Prop :=
  ∃ n, eval D doc n s v = some b

/-- `v` is valid against the document's root schema. -/
def Valid (D : Dialect L) (doc : Document) (v : Inst L) : Prop := Decides D doc doc.root v true

/-- `v` is invalid against the document's root schema. -/
def Invalid (D : Dialect L) (doc : Document) (v : Inst L) : Prop := Decides D doc doc.root v false

/-- The checker: evaluate the root schema with `fuel`. -/
def validate (D : Dialect L) (doc : Document) (fuel : Nat) (v : Inst L) : Option Bool :=
  eval D doc fuel doc.root v

end

/-- Map a plan's subinstances along a change of atoms. -/
def Plan.mapInst {A B : Type} (f : A → B) (p : Plan A) : Plan B :=
  ⟨p.queries.map (Prod.map id (Inst.map f)), p.verdict⟩

/-- `f` embeds the atoms of `D₁` into those of `D₂`: injectively, with the same leaf types,
and with the same regular-expression oracle. -/
structure Dialect.Embeds {A B : Type} (D₁ : Dialect A) (D₂ : Dialect B) (f : A → B) : Prop where
  injective : ∀ x y, f x = f y → x = y
  leafTypes : ∀ x, D₂.leafTypes (f x) = D₁.leafTypes x
  regex : D₂.regex = D₁.regex

/-- The JSON dialect: no extra atoms, and the given regular-expression oracle. -/
def Dialect.json (regex : String → String → Option Bool) : Dialect Empty := ⟨Empty.elim, regex⟩

/-- ECMA-262 `SyntaxCharacter`s. -/
def regexSyntax : List Char := "^$\\.*+?()[]{}|".toList

/-- A pattern body of literal characters: any character that is not a `SyntaxCharacter`, or an
escaped `SyntaxCharacter` or `/` (an `IdentityEscape` in Unicode mode). -/
def regexLiteral? : List Char → Option (List Char)
  | [] => some []
  | '\\' :: c :: cs => if regexSyntax.contains c || c == '/' then (c :: ·) <$> regexLiteral? cs else none
  | c :: cs => if regexSyntax.contains c then none else (c :: ·) <$> regexLiteral? cs

/-- A sound fragment of ECMA-262: `^` followed by literal characters (`regexLiteral?`), which
matches exactly the strings with that prefix. Every other pattern is unsupported (`none`). -/
def prefixRegex (p : String) (s : String) : Option Bool :=
  match p.toList with
  | '^' :: body => (regexLiteral? body).map (·.isPrefixOf s.toList)
  | _ => none

end Silmaril.Formats.JsonSchema
