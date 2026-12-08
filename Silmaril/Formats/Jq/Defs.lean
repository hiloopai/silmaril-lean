module

public import Lean.Data.Json.Basic
public import Silmaril.Formats.Json.Tree.Defs

/-!
# The `jq` 1.8.1 query language (core slice)

A clean, total, carrier-generic formalization of the core `jq` 1.8.1 query language
(pinned to upstream `jqlang/jq` tag `jq-1.8.1`, `src/parser.y` and `src/lexer.l`).

## What this slice covers

1. **Exact decimal numbers (`Num`)**:
   exact finite decimals `mantissa * 10^exponent` with exact ordering, arithmetic (`+`, `-`, `*`,
   unary `-`), truncation toward zero (for array indexing), and floor/ceil (for slicing).
   No IEEE-754 binary64 truncation or NaN/Infinity is performed in this slice.
2. **Generic JSON carrier (`JsonCarrier`)**:
   a view/constructor typeclass with instances for `Lean.Json` (enabling direct conversion to
   `Silmaril.Cli.Jq.JsonCodec.QueryEngine` without importing `Silmaril.Cli`) and
   `Silmaril.Formats.Json.Tree Decimal` (`Silmaril.Formats.Json.Tree.Rfc`).
3. **AST (`Expr`, `Literal`, `BinOp`, `ObjKey`, `ObjEntry`)**:
   identity `.`, literals (`null`, booleans, numbers, strings), pipe `|`, comma `,`,
   field access `.foo` / `."foo"` (and optional `?`), indexing `.[q]` / `[q]`,
   slicing `.[a:b]` / `.[a:]` / `.[:b]`, iterator `.[]` / `[]`, postfix optional `?`,
   `try ... catch ...`, array construction `[q]` / `[]`, object construction `{...}`
   (including shorthand `{a}`, `{"a"}`, computed keys `{(e): v}`, and Cartesian-product outputs),
   conditionals `if ... then ... elif ... else ... end`, defined-or `//`, boolean `and`/`or`,
   total-order comparisons `== != < <= > >=`, arithmetic `+ - *` and unary `-`,
   `empty`, `select(f)`, variable lookup `$name`, and core builtins
   (`not`, `type`, `length`, `keys`, `keys_unsorted`, `values`, `has`, `map`, `first`, `last`,
   `reverse`, `error`).
4. **Lexer & parser (`tokenize`, `parse`)**:
   matches `jq` 1.8.1 precedence (`|` right-assoc < `,` left-assoc < `//` right-assoc <
   `or` < `and` < comparisons < `+ -` < `*` < unary `-` < postfix) and explicitly rejects
   recognized unsupported `jq` 1.8.1 constructs with `ParseError.unsupported`.
5. **Total operational semantics (`Outcome`, `Env`, `eval`, `compile`, `run`)**:
   ordered multi-value output streams with error short-circuiting that preserves outputs emitted
   before a runtime error (matching `jq`'s streaming evaluation and `Silmaril.Cli.Jq.FilterOutcome`).

See `featureChecklist` for the explicit inventory of supported, diverging, and unsupported
`jq` 1.8.1 query features.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Formats.Jq

/-! ## Version and upstream feature checklist -/

/-- The pinned upstream `jq` version (`jqlang/jq` tag `jq-1.8.1`). -/
def jqVersion : String := "1.8.1"

/-- Support classification for a `jq` 1.8.1 query-language feature in this slice. -/
inductive FeatureStatus where
  /-- Implemented and tested in this slice. -/
  | supported
  /-- Implemented with an explicit semantic divergence from `jq` 1.8.1 (see `notes`). -/
  | diverges
  /-- Recognized and explicitly rejected (or deferred to a follow-up slice). -/
  | unsupported
deriving DecidableEq, Repr, Inhabited

/-- One entry in the upstream `jq` 1.8.1 query feature checklist. -/
structure FeatureEntry where
  feature : String
  status : FeatureStatus
  notes : String
deriving DecidableEq, Repr, Inhabited

/-- Explicit inventory of `jq` 1.8.1 query-language features in this core slice. -/
def featureChecklist : List FeatureEntry :=
  [ ⟨"Identity (.), field (.foo, .\"foo\"), index (.[q]), slice (.[a:b]), iterator (.[])",
      .supported,
      "Includes chained postfix forms, null propagation, negative indices, trunc indexing, floor/ceil slicing, and optional (?) variants."⟩,
    ⟨"Pipe (|) and comma (,) with jq 1.8.1 precedence", .supported,
      "Comma binds tighter than pipe; pipe is right-associative; comma is left-associative."⟩,
    ⟨"Literals (null, true, false, numbers, JSON strings with escapes)", .supported,
      "Supports JSON escapes including \\uXXXX and UTF-16 surrogate pairs."⟩,
    ⟨"Array ([q], []) and object ({...}) constructors", .supported,
      "Supports literal keys, shorthand {a} / {\"a\"}, computed keys {(e): v}, DictExpr (| inside values), Cartesian product ordering, and last-wins duplicate keys."⟩,
    ⟨"Optional (?) and try ... catch ...", .supported,
      "Preserves outputs emitted before an error; try e / e? suppresses error to empty."⟩,
    ⟨"Selection & control flow (empty, select, if/then/elif/else/end, //, and, or, not)",
      .supported,
      "Short-circuiting and/or, optional else (defaults to .), defined-or (//) over truthy streams."⟩,
    ⟨"Total-order comparisons (==, !=, <, <=, >, >=)", .supported,
      "Exact jq type order: null < false < true < number < string < array < object."⟩,
    ⟨"Arithmetic (+, -, *, /, %, unary -)", .diverges,
      "Includes jq overloading: + on numbers/strings/arrays/objects/null, - on numbers/arrays, * on numbers/strings/objects, / on numbers and strings (split), % on truncated integers (C-style remainder). Exact finite decimals (Num); non-terminating / truncates at defaultDivPrecision (16) fractional digits (NOT IEEE-754 binary64)."⟩,
    ⟨"Core builtins (type, length, keys, keys_unsorted, values, has, map, first, last, reverse, error)",
      .supported,
      "Extensible via Expr.builtin."⟩,
    ⟨"External variable lookup ($name) and lexical binding / destructuring (as, [...], {...}, ?//)",
      .supported,
      "Supports Env lookup (CLI --arg/--argjson/$ARGS), E as $x | B, array/object destructuring (including {$a}, {$a: pat}, {(k): pat}), alternative destructuring (?//) with null defaults, and lexical shadowing."⟩,
    ⟨"Stateful stream folds (reduce, foreach)", .supported,
      "Supports reduce E as P (init; update) and foreach E as P (init; update [; extract]) with full destructuring, multi-output updates/extracts, and jq 1.8.1 empty-update null reset."⟩,
    ⟨"Scoped user-defined filters (def f: ...; ... and def f(a; $b): ...; ...)", .diverges,
      "Supports arity overloading, lexical closures, shadowing, call-by-name filter params (f), call-by-value params ($x), and bounded recursion with explicit call-depth fuel (defaultCallFuel := 64; NOT unbounded recursion — exceeding fuel returns EvalError.callDepthExceeded)."⟩,
    ⟨"Path tracking and update/assignment (path, getpath, setpath, delpaths, del, |=, =, +=, -=, *=, /=, %=, //=)",
      .supported,
      "Typed JqPath (field, index, and slice {\"start\",\"end\"} segments), auto-vivification, null-padding, array slice splice/update/delete, reverse-order multi-deletion, |= empty deletion, and original-root RHS for =/+=/-=/*=//=/%=/ //=. String slice updates/deletes are rejected matching jq 1.8.1."⟩,
    ⟨"Recursive descent (.., recurse, recurse(f), recurse(f; cond)) with path tracking",
      .diverges,
      "Pre-order DFS over containers integrated with path(..), .. |= ..., and del(.. | ...). Bounded by defaultValueDepth (256) for ../recurse and defaultCallFuel (64) for recurse(f)/recurse(f; cond) (exceeding fuel returns EvalError.callDepthExceeded)."⟩,
    ⟨"String interpolation (\"...\\(expr)...\", @fmt \"...\\(expr)...\") and @format filters",
      .diverges,
      "Supports @text, @json, @base64, @base64d, @uri, @urid, @html, @csv, @tsv, @sh and arbitrarily nested string interpolation. @base64d/@urid use strict UTF-8 (String.fromUTF8?); @json renders Num exact decimals."⟩,
    ⟨"Non-local labeled break (label $x | body, break $x)", .diverges,
      "Matches jq 1.8.1 stream truncation, nested labels, foreach/reduce break, and try/catch/? interaction. Unbound break $missing is reported as a runtime EvalError.breakLabel rather than a compile-time error."⟩,
    ⟨"Numeric representation", .diverges,
      "Uses exact arbitrary-precision finite decimals (Num); no IEEE-754 float64 truncation, NaN, or Infinity. Division (/) uses exact terminating decimal long division up to defaultDivPrecision (16) fractional digits (truncating non-terminating quotients); modulo (%) truncates both operands toward zero without int64 overflow."⟩,
    ⟨"Lean.Json carrier object key order", .diverges,
      "Lean.Json.obj stores keys in Ord String tree order, so .[] and keys_unsorted emit sorted order on Lean.Json; Json.Tree.Rfc preserves insertion order."⟩,
    ⟨"Json.Tree.Rfc unpaired UTF-16 surrogates", .diverges,
      "Unpaired surrogates in UTF-16 Units are mapped to U+FFFD when viewed as String; scalar Unicode strings round-trip exactly."⟩,
    ⟨"Stream pull (input, inputs) via shared cursor (Silmaril.Formats.Jq.Stream)", .diverges,
      "Pure cursor-threading evaluator evalStream / runCompiledStream / runStream over InputStream V (StreamItem.value / parseError). Threads one shared cursor across comma, pipe, binOps, constructors, try/catch, reduce/foreach, and label/break; lazy 1-by-1 pull for inputs | rhs and reduce/foreach inputs; eager pull for inputs inside non-piped subexpressions. Pure per-value eval keeps input/inputs as unknownBuiltin."⟩,
    ⟨"Modules (module/import/include)", .unsupported,
      "Explicitly rejected by parser with ParseError.unsupported."⟩,
    ⟨"$__loc__ source location object", .unsupported,
      "Explicitly rejected by parser with ParseError.unsupported."⟩,
    ⟨"Regexes, math/date/I/O builtins", .unsupported,
      "Deferred to follow-up slices."⟩ ]

/-! ## Exact decimal numbers (`Num`) -/

/-- Exact finite decimal `mantissa * 10^exponent`. -/
structure Num where
  mantissa : Int
  exponent : Int
deriving DecidableEq, Repr, Inhabited

namespace Num

/-- Integer as an exact decimal. -/
def ofInt (n : Int) : Num := ⟨n, 0⟩

/-- Natural number as an exact decimal. -/
def ofNat (n : Nat) : Num := ⟨Int.ofNat n, 0⟩

/-- Negation. -/
def neg (x : Num) : Num := ⟨-x.mantissa, x.exponent⟩

/-- Absolute value. -/
def abs (x : Num) : Num := ⟨Int.ofNat x.mantissa.natAbs, x.exponent⟩

/-- Multiply an integer by `10^k`. -/
def scalePow10 (m : Int) (k : Nat) : Int :=
  m * Int.ofNat (10 ^ k)

/-- Exact mathematical comparison of two finite decimals. -/
def cmp (x y : Num) : Ordering :=
  if x.exponent ≥ y.exponent then
    compare (scalePow10 x.mantissa (x.exponent - y.exponent).toNat) y.mantissa
  else
    compare x.mantissa (scalePow10 y.mantissa (y.exponent - x.exponent).toNat)

/-- Mathematical equality of two finite decimals (e.g. `1 == 1.0`, `0 == -0`). -/
def equiv (x y : Num) : Bool :=
  cmp x y == .eq

/-- Exact addition of two finite decimals. -/
def add (x y : Num) : Num :=
  if x.exponent ≥ y.exponent then
    ⟨scalePow10 x.mantissa (x.exponent - y.exponent).toNat + y.mantissa, y.exponent⟩
  else
    ⟨x.mantissa + scalePow10 y.mantissa (y.exponent - x.exponent).toNat, x.exponent⟩

/-- Exact subtraction of two finite decimals. -/
def sub (x y : Num) : Num :=
  add x (neg y)

/-- Exact multiplication of two finite decimals. -/
def mul (x y : Num) : Num :=
  ⟨x.mantissa * y.mantissa, x.exponent + y.exponent⟩

/-- Truncation toward zero (used by `jq` array indexing `.[n]`). -/
def truncInt (x : Num) : Int :=
  if x.exponent ≥ 0 then
    scalePow10 x.mantissa x.exponent.toNat
  else
    let d := 10 ^ (-x.exponent).toNat
    let q := x.mantissa.natAbs / d
    if x.mantissa < 0 then -Int.ofNat q else Int.ofNat q

/-- Floor toward `-∞` (used by `jq` slice start `.[a:b]`). -/
def floorInt (x : Num) : Int :=
  if x.exponent ≥ 0 then
    scalePow10 x.mantissa x.exponent.toNat
  else
    let d := 10 ^ (-x.exponent).toNat
    let q := x.mantissa.natAbs / d
    let r := x.mantissa.natAbs % d
    if x.mantissa < 0 then
      if r == 0 then -Int.ofNat q else -Int.ofNat (q + 1)
    else
      Int.ofNat q

/-- Ceiling toward `+∞` (used by `jq` slice end `.[a:b]`). -/
def ceilInt (x : Num) : Int :=
  -(floorInt (neg x))

/-- Default maximum fractional digits produced by `Num.div?` for non-terminating decimal quotients.
Explicitly NOT IEEE-754 binary64: exact for terminating decimals up to this precision,
truncated at `defaultDivPrecision` fractional digits otherwise. -/
def defaultDivPrecision : Nat := 16

/-- Decimal long division helper: extends quotient `q` with remainder `r` modulo `den` (`den > 0`)
for up to `steps` additional fractional digits, stopping early when `r = 0`. -/
def divFracLoop (den : Nat) : Nat → Nat → Nat → Int → Num
  | 0, q, _, exp => ⟨Int.ofNat q, exp⟩
  | steps + 1, q, r, exp =>
    if r == 0 then ⟨Int.ofNat q, exp⟩
    else
      let r10 := r * 10
      divFracLoop den steps (q * 10 + r10 / den) (r10 % den) (exp - 1)

/-- Decimal division `x / y` (returns `none` on division by zero).
Exact for terminating decimals within `maxFracDigits`; truncates non-terminating quotients
at `maxFracDigits` fractional digits (not IEEE-754 binary64). -/
def div? (x y : Num) (maxFracDigits : Nat := defaultDivPrecision) : Option Num :=
  if y.mantissa == 0 then none
  else if x.mantissa == 0 then some (ofNat 0)
  else
    let neg := (x.mantissa < 0) != (y.mantissa < 0)
    let num := x.mantissa.natAbs
    let den := y.mantissa.natAbs
    let baseExp := x.exponent - y.exponent
    let res := divFracLoop den maxFracDigits (num / den) (num % den) baseExp
    some (if neg then Num.neg res else res)

/-- Truncated integer modulo matching `jq` 1.8.1 (`%` truncates both operands toward zero
and returns the C-style remainder with the dividend's sign; returns `none` if divisor truncates to 0).
Uses arbitrary-precision `Int` (no `int64` overflow). -/
def mod? (x y : Num) : Option Num :=
  let a := truncInt x
  let b := truncInt y
  if b == 0 then none
  else
    let r := Int.ofNat (a.natAbs % b.natAbs)
    some (ofInt (if a < 0 then -r else r))

/-- Exact conversion to `Lean.JsonNumber`. -/
def toLeanJsonNumber (x : Num) : Lean.JsonNumber :=
  if x.exponent ≥ 0 then
    ⟨scalePow10 x.mantissa x.exponent.toNat, 0⟩
  else
    ⟨x.mantissa, (-x.exponent).toNat⟩

/-- Exact conversion from `Lean.JsonNumber`. -/
def ofLeanJsonNumber (n : Lean.JsonNumber) : Num :=
  ⟨n.mantissa, -(Int.ofNat n.exponent)⟩

/-- Exact conversion to `Silmaril.Formats.Json.Decimal`. -/
def toDecimal (x : Num) : Silmaril.Formats.Json.Decimal :=
  ⟨x.mantissa < 0, x.mantissa.natAbs, x.exponent⟩

/-- Exact conversion from `Silmaril.Formats.Json.Decimal`. -/
def ofDecimal (d : Silmaril.Formats.Json.Decimal) : Num :=
  ⟨if d.negative then -Int.ofNat d.coefficient else Int.ofNat d.coefficient, d.exponent⟩

end Num

/-! ## Generic JSON carrier typeclass -/

/-- One-step structural view of a JSON value. -/
inductive JsonView (V : Type) where
  | null
  | bool (b : Bool)
  | number (n : Num)
  | string (s : String)
  | array (elems : List V)
  | object (entries : List (String × V))
deriving Repr

/-- Generic JSON value carrier interface for `jq` evaluation.
Allows the same `jq` evaluator and theorems to run over `Lean.Json`,
`Silmaril.Formats.Json.Tree Decimal`, or any custom JSON representation. -/
class JsonCarrier (V : Type) where
  view : V → JsonView V
  mkNull : V
  mkBool : Bool → V
  mkNumber : Num → V
  mkString : String → V
  mkArray : List V → V
  mkObject : List (String × V) → V

/-- Lawful round-trip properties for a `JsonCarrier`. -/
class LawfulJsonCarrier (V : Type) [JsonCarrier V] : Prop where
  view_mkNull : JsonCarrier.view (JsonCarrier.mkNull (V := V)) = .null
  view_mkBool : ∀ b, JsonCarrier.view (JsonCarrier.mkBool (V := V) b) = .bool b
  view_mkString : ∀ s, JsonCarrier.view (JsonCarrier.mkString (V := V) s) = .string s
  view_mkArray : ∀ xs, JsonCarrier.view (JsonCarrier.mkArray (V := V) xs) = .array xs

/-- Insert/update an entry in an association list with last-wins key deduplication
while preserving the first-seen key order (matching `jq` object construction). -/
def setAssoc {V : Type} (entries : List (String × V)) (k : String) (v : V) :
    List (String × V) :=
  match entries with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' == k then (k, v) :: rest
    else (k', v') :: setAssoc rest k v

/-- Deduplicate an entry list left-to-right with last-wins semantics. -/
def normalizeEntries {V : Type} (entries : List (String × V)) : List (String × V) :=
  entries.foldl (fun acc (k, v) => setAssoc acc k v) []

/-- Look up the last occurrence of `k` in an entry list (last-wins). -/
def lookupAssoc {V : Type} (entries : List (String × V)) (k : String) : Option V :=
  entries.foldl (fun acc (k', v) => if k' == k then some v else acc) none

/-- Check whether `k` occurs in an entry list. -/
def hasAssoc {V : Type} (entries : List (String × V)) (k : String) : Bool :=
  entries.any (fun (k', _) => k' == k)

/-- Simple total insertion sort for `List String` (for `keys` and object comparison). -/
def insertStringSorted (s : String) : List String → List String
  | [] => [s]
  | x :: xs => if compare s x != .gt then s :: x :: xs else x :: insertStringSorted s xs

/-- Sort a list of strings in ascending lexicographical order. -/
def sortStrings : List String → List String
  | [] => []
  | x :: xs => insertStringSorted x (sortStrings xs)

/-- Sort object entries by key in ascending lexicographical order. -/
def insertEntrySorted {V : Type} (e : String × V) : List (String × V) → List (String × V)
  | [] => [e]
  | x :: xs => if compare e.1 x.1 != .gt then e :: x :: xs else x :: insertEntrySorted e xs

/-- Sort object entries by key. -/
def sortEntries {V : Type} : List (String × V) → List (String × V)
  | [] => []
  | x :: xs => insertEntrySorted x (sortEntries xs)

/-! ### Concrete carrier instances -/

/-- `JsonCarrier` instance for `Lean.Json`.
Note: `Lean.Json.obj` stores keys in `Ord String` tree order; `Lean.Json.mkObj` applies
last-wins insertion into that tree. -/
instance instJsonCarrierLeanJson : JsonCarrier Lean.Json where
  view
    | .null => .null
    | .bool b => .bool b
    | .num n => .number (Num.ofLeanJsonNumber n)
    | .str s => .string s
    | .arr xs => .array xs.toList
    | .obj kvs => .object kvs.toList
  mkNull := .null
  mkBool := .bool
  mkNumber n := .num (Num.toLeanJsonNumber n)
  mkString := .str
  mkArray xs := .arr xs.toArray
  mkObject kvs := Lean.Json.mkObj kvs

/-- Decode UTF-16 code units to a `String`, replacing unpaired surrogates with U+FFFD.
Agrees with `Silmaril.Formats.Json.unitsString?` on all scalar Unicode strings. -/
def unitsToStringLossy : Silmaril.Formats.Json.Units → String
  | us => String.ofList (go us)
where
  go : List UInt16 → List Char
    | [] => []
    | u :: us =>
      if 0xD800 ≤ u.toNat && u.toNat ≤ 0xDBFF then
        match us with
        | v :: rest =>
          if 0xDC00 ≤ v.toNat && v.toNat ≤ 0xDFFF then
            Char.ofNat (0x10000 + (u.toNat - 0xD800) * 0x400 + v.toNat - 0xDC00) :: go rest
          else
            '\uFFFD' :: go (v :: rest)
        | [] => ['\uFFFD']
      else if 0xDC00 ≤ u.toNat && u.toNat ≤ 0xDFFF then
        '\uFFFD' :: go us
      else
        Char.ofNat u.toNat :: go us

/-- `JsonCarrier` instance for `Silmaril.Formats.Json.Tree.Rfc` (`Tree Decimal`).
Preserves object key insertion order with last-wins deduplication on `mkObject`. -/
instance instJsonCarrierJsonTreeRfc : JsonCarrier Silmaril.Formats.Json.Tree.Rfc where
  view
    | .scalar none => .null
    | .scalar (some (.bool b)) => .bool b
    | .scalar (some (.number d)) => .number (Num.ofDecimal d)
    | .scalar (some (.string us)) => .string (unitsToStringLossy us)
    | .array xs => .array xs
    | .object kvs => .object (kvs.map fun (k, v) => (unitsToStringLossy k, v))
  mkNull := .scalar none
  mkBool b := .scalar (some (.bool b))
  mkNumber n := .scalar (some (.number (Num.toDecimal n)))
  mkString s := .scalar (some (.string (Silmaril.Formats.Json.stringUnits s)))
  mkArray xs := .array xs
  mkObject kvs :=
    .object ((normalizeEntries kvs).map fun (k, v) => (Silmaril.Formats.Json.stringUnits k, v))

/-! ## Generic value operations (`typeName`, `isFalsy`, `compareVal`, `deepMerge`) -/

/-- `jq` type name string (`type` builtin). -/
def typeName {V : Type} [JsonCarrier V] (v : V) : String :=
  match JsonCarrier.view v with
  | .null => "null"
  | .bool _ => "boolean"
  | .number _ => "number"
  | .string _ => "string"
  | .array _ => "array"
  | .object _ => "object"

/-- Only `false` and `null` are falsy in `jq`; all other values are truthy. -/
def isFalsy {V : Type} [JsonCarrier V] (v : V) : Bool :=
  match JsonCarrier.view v with
  | .null => true
  | .bool false => true
  | _ => false

/-- Type rank in `jq`'s total order:
`null < false < true < number < string < array < object`. -/
def typeRank {V : Type} [JsonCarrier V] (v : V) : Nat :=
  match JsonCarrier.view v with
  | .null => 0
  | .bool false => 1
  | .bool true => 2
  | .number _ => 3
  | .string _ => 4
  | .array _ => 5
  | .object _ => 6

/-- Default recursion bound for deep value comparison and deep object merge. -/
def defaultValueDepth : Nat := 256

mutual
  /-- Fuel-bounded total comparison matching `jq` 1.8.1's ordering:
  `null < false < true < number < string < array < object`. -/
  def compareValFuel {V : Type} [JsonCarrier V] : Nat → V → V → Ordering
    | 0, _, _ => .eq
    | fuel + 1, a, b =>
      let ra := typeRank a
      let rb := typeRank b
      if ra != rb then compare ra rb
      else
        match JsonCarrier.view a, JsonCarrier.view b with
        | .null, .null => .eq
        | .bool x, .bool y => compare x y
        | .number x, .number y => Num.cmp x y
        | .string x, .string y => compare x y
        | .array xs, .array ys => compareListFuel fuel xs ys
        | .object xs, .object ys =>
          let sxs := sortEntries (normalizeEntries xs)
          let sys := sortEntries (normalizeEntries ys)
          match compareStringLists (sxs.map Prod.fst) (sys.map Prod.fst) with
          | .eq => compareListFuel fuel (sxs.map Prod.snd) (sys.map Prod.snd)
          | ord => ord
        | _, _ => .eq

  def compareListFuel {V : Type} [JsonCarrier V] : Nat → List V → List V → Ordering
    | _, [], [] => .eq
    | _, [], _ :: _ => .lt
    | _, _ :: _, [] => .gt
    | fuel, x :: xs, y :: ys =>
      match compareValFuel fuel x y with
      | .eq => compareListFuel fuel xs ys
      | ord => ord

  def compareStringLists : List String → List String → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys =>
      match compare x y with
      | .eq => compareStringLists xs ys
      | ord => ord
end

/-- Compare two JSON values in `jq`'s total order. -/
def compareVal {V : Type} [JsonCarrier V] (a b : V) : Ordering :=
  compareValFuel defaultValueDepth a b

/-- `jq` value equality (`==`). -/
def eqVal {V : Type} [JsonCarrier V] (a b : V) : Bool :=
  compareVal a b == .eq

/-- Recursive object merge (`*` on two objects in `jq`). -/
def deepMergeFuel {V : Type} [JsonCarrier V] : Nat → V → V → V
  | 0, _, b => b
  | fuel + 1, a, b =>
    match JsonCarrier.view a, JsonCarrier.view b with
    | .object xs, .object ys =>
      let base := normalizeEntries xs
      let merged := (normalizeEntries ys).foldl (fun acc (k, vb) =>
        match lookupAssoc acc k with
        | some va => setAssoc acc k (deepMergeFuel fuel va vb)
        | none => setAssoc acc k vb) base
      JsonCarrier.mkObject merged
    | _, _ => b

/-! ## Query AST -/

/-- Literal JSON scalars in `jq` filter syntax. -/
inductive Literal where
  | null
  | bool (b : Bool)
  | number (n : Num)
  | string (s : String)
deriving DecidableEq, Repr, Inhabited

/-- Binary operators supported in this core slice. -/
inductive BinOp where
  | or
  | and
  | eq
  | neq
  | lt
  | le
  | gt
  | ge
  | add
  | sub
  | mul
  | div
  | mod
deriving DecidableEq, Repr, Inhabited

/-- Key specification inside an object constructor `{ ... }`. -/
inductive ObjKey (E : Type) where
  | lit (name : String)
  | expr (keyExpr : E)
deriving DecidableEq, BEq, Repr

/-- One entry inside an object constructor `{ ... }`. -/
structure ObjEntry (E : Type) where
  key : ObjKey E
  val : E
deriving DecidableEq, BEq, Repr

/-- Key specification inside an object destructuring pattern `{ ... }`. -/
inductive PatObjKey (E : Type) where
  | lit (name : String)
  | expr (keyExpr : E)
deriving DecidableEq, BEq, Repr

/-- One entry inside an object destructuring pattern `{ ... }`. -/
inductive PatObjEntry (E P : Type) where
  | field (key : PatObjKey E) (pat : P)
  | bindVar (name : String) (pat? : Option P)
deriving DecidableEq, BEq, Repr

/-- Destructuring pattern for `expr as P | body` (and `?//` alternation). -/
inductive Pattern (E : Type) where
  | var (name : String)
  | array (pats : List (Pattern E))
  | object (entries : List (PatObjEntry E (Pattern E)))
deriving BEq, Repr

mutual
  /-- Collect all variable names bound by a destructuring pattern. -/
  def Pattern.boundVars {E : Type} : Pattern E → List String
    | .var name => [name]
    | .array pats => boundVarsList pats
    | .object entries => boundVarsObjEntries entries

  def boundVarsList {E : Type} : List (Pattern E) → List String
    | [] => []
    | p :: ps => p.boundVars ++ boundVarsList ps

  def boundVarsObjEntries {E : Type} : List (PatObjEntry E (Pattern E)) → List String
    | [] => []
    | .field _ p :: rest => p.boundVars ++ boundVarsObjEntries rest
    | .bindVar name none :: rest => name :: boundVarsObjEntries rest
    | .bindVar name (some p) :: rest => name :: p.boundVars ++ boundVarsObjEntries rest
end

/-- Update/assignment operators supported in `Expr.update`. -/
inductive AssignOp where
  | pipe
  | set
  | add
  | sub
  | mul
  | div
  | mod
  | definedOr
deriving DecidableEq, BEq, Repr, Inhabited

/-- Formal parameter of a user-defined filter `def f(p1; p2): body; rest`. -/
inductive Param where
  /-- Call-by-name filter parameter `f` (bound as a 0-arity closure capturing caller scope). -/
  | filter (name : String)
  /-- Call-by-value variable parameter `$x` (evaluated on caller `.` and bound in `Env`). -/
  | val (name : String)
deriving DecidableEq, BEq, Repr

/-- Core `jq` 1.8.1 query AST. -/
inductive Expr where
  | identity
  | lit (l : Literal)
  | pipe (lhs rhs : Expr)
  | comma (lhs rhs : Expr)
  | field (target : Expr) (name : String) (opt : Bool)
  | index (target idx : Expr) (opt : Bool)
  | slice (target : Expr) (start? stop? : Option Expr) (opt : Bool)
  | iter (target : Expr) (opt : Bool)
  | optional (inner : Expr)
  | tryCatch (body : Expr) (handler : Option Expr)
  | array (elem : Option Expr)
  | object (entries : List (ObjEntry Expr))
  | cond (pred thenBranch elseBranch : Expr)
  | definedOr (lhs rhs : Expr)
  | binOp (op : BinOp) (lhs rhs : Expr)
  | neg (inner : Expr)
  | empty
  | select (pred : Expr)
  | var (name : String)
  | bind (val : Expr) (pats : List (Pattern Expr)) (body : Expr)
  | reduce (source : Expr) (pats : List (Pattern Expr)) (init update : Expr)
  | foreach (source : Expr) (pats : List (Pattern Expr)) (init update : Expr)
      (extract : Option Expr)
  | defFunc (name : String) (params : List Param) (body rest : Expr)
  | update (op : AssignOp) (lhs rhs : Expr)
  | label (name : String) (body : Expr)
  | breakLabel (name : String)
  | builtin (name : String) (args : List Expr)
deriving BEq, Repr

instance : Inhabited Expr := ⟨.identity⟩

/-! ## Lexer -/

/-- Lexical tokens for `jq` 1.8.1 queries. -/
inductive Token where
  | dot
  | dotField (name : String)
  | recDotDot
  | pipe
  | comma
  | colon
  | semicolon
  | question
  | lParen | rParen
  | lBracket | rBracket
  | lBrace | rBrace
  | definedOr
  | eq | neq | lt | le | gt | ge
  | plus | minus | star | slash | percent
  | assignOp (op : String)
  | altDestruct
  | kw (name : String)
  | ident (name : String)
  | var (name : String)
  | format (name : String)
  | num (n : Num)
  | str (s : String)
  | strStart
  | strChunk (s : String)
  | interpStart
  | interpEnd
  | strEnd
deriving DecidableEq, Repr

/-- Parse / lex errors with explicit distinction for unsupported `jq` 1.8.1 constructs. -/
inductive ParseError where
  | lexError (msg : String)
  | syntaxError (msg : String)
  | unsupported (construct : String)
deriving DecidableEq, Repr, Inhabited

/-- Render a `ParseError` as a human-readable diagnostic string. -/
def ParseError.render : ParseError → String
  | .lexError m => "jq: lex error: " ++ m
  | .syntaxError m => "jq: syntax error: " ++ m
  | .unsupported c => "jq: unsupported construct in core slice: " ++ c

def isIdentStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

def isIdentCont (c : Char) : Bool :=
  isIdentStart c || ('0' ≤ c && c ≤ '9')

def isDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def jqKeywords : List String :=
  [ "as", "def", "module", "import", "include", "if", "then", "else", "elif",
    "reduce", "foreach", "end", "and", "or", "try", "catch", "label", "break" ]

def takeWhileChars (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if p c then
      let (taken, rest) := takeWhileChars p cs
      (c :: taken, rest)
    else
      ([], c :: cs)

def skipComment : List Char → List Char
  | [] => []
  | '\n' :: cs => cs
  | '\\' :: '\r' :: '\n' :: cs => skipComment cs
  | '\\' :: '\n' :: cs => skipComment cs
  | '\\' :: '\\' :: cs => skipComment cs
  | _ :: cs => skipComment cs

def digitsToNat : List Char → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => digitsToNat cs (acc * 10 + (c.toNat - '0'.toNat))

def parseNumChars (cs : List Char) : Option (Num × List Char) :=
  let (intPart, r1) := takeWhileChars isDigit cs
  let (fracPart, r2) :=
    match r1 with
    | '.' :: rest =>
      let (fd, r') := takeWhileChars isDigit rest
      (fd, r')
    | _ => ([], r1)
  if intPart.isEmpty && fracPart.isEmpty then none
  else
    let allDigits := intPart ++ fracPart
    let mantissa := Int.ofNat (digitsToNat allDigits 0)
    let baseExp : Int := -Int.ofNat fracPart.length
    match r2 with
    | 'e' :: rest | 'E' :: rest =>
      let (negExp, r3) :=
        match rest with
        | '+' :: r => (false, r)
        | '-' :: r => (true, r)
        | r => (false, r)
      let (expDigits, r4) := takeWhileChars isDigit r3
      if expDigits.isEmpty then none
      else
        let eVal := Int.ofNat (digitsToNat expDigits 0)
        let exp := if negExp then baseExp - eVal else baseExp + eVal
        some (⟨mantissa, exp⟩, r4)
    | _ =>
      some (⟨mantissa, baseExp⟩, r2)

def parseHex4 : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: rest =>
    match hexVal a, hexVal b, hexVal c, hexVal d with
    | some va, some vb, some vc, some vd =>
      some (((va * 16 + vb) * 16 + vc) * 16 + vd, rest)
    | _, _, _, _ => none
  | _ => none

/-- Result of scanning one string chunk up to either closing `"` or interpolation `\(`. -/
inductive StringChunkResult where
  | closed (text : String) (rest : List Char)
  | interp (text : String) (rest : List Char)
deriving Repr

/-- Lexer delimiter mode stack for tracking nested `(` inside `\(...\)` string interpolation. -/
inductive LexMode where
  | inParen
  | inInterp
deriving DecidableEq, Repr

def lexStringChunkFuel : Nat → List Char → List Char → Except ParseError StringChunkResult
  | 0, _, _ => .error (.lexError "unterminated string")
  | fuel + 1, cs, acc =>
    match cs with
    | [] => .error (.lexError "unterminated string literal")
    | '"' :: rest => .ok (.closed (String.ofList acc.reverse) rest)
    | '\\' :: '(' :: rest => .ok (.interp (String.ofList acc.reverse) rest)
    | '\\' :: '"' :: rest => lexStringChunkFuel fuel rest ('"' :: acc)
    | '\\' :: '\\' :: rest => lexStringChunkFuel fuel rest ('\\' :: acc)
    | '\\' :: '/' :: rest => lexStringChunkFuel fuel rest ('/' :: acc)
    | '\\' :: 'b' :: rest => lexStringChunkFuel fuel rest (Char.ofNat 0x08 :: acc)
    | '\\' :: 'f' :: rest => lexStringChunkFuel fuel rest (Char.ofNat 0x0C :: acc)
    | '\\' :: 'n' :: rest => lexStringChunkFuel fuel rest ('\n' :: acc)
    | '\\' :: 'r' :: rest => lexStringChunkFuel fuel rest ('\r' :: acc)
    | '\\' :: 't' :: rest => lexStringChunkFuel fuel rest ('\t' :: acc)
    | '\\' :: 'u' :: rest =>
      match parseHex4 rest with
      | none => .error (.lexError "invalid \\uXXXX escape")
      | some (u1, r1) =>
        if 0xD800 ≤ u1 && u1 ≤ 0xDBFF then
          match r1 with
          | '\\' :: 'u' :: r2 =>
            match parseHex4 r2 with
            | some (u2, r3) =>
              if 0xDC00 ≤ u2 && u2 ≤ 0xDFFF then
                let cp := 0x10000 + (u1 - 0xD800) * 0x400 + (u2 - 0xDC00)
                lexStringChunkFuel fuel r3 (Char.ofNat cp :: acc)
              else .error (.lexError "invalid low surrogate in \\u escape")
            | none => .error (.lexError "invalid surrogate pair \\u escape")
          | _ => .error (.lexError "unpaired high surrogate in \\u escape")
        else if 0xDC00 ≤ u1 && u1 ≤ 0xDFFF then
          .error (.lexError "unpaired low surrogate in \\u escape")
        else
          lexStringChunkFuel fuel r1 (Char.ofNat u1 :: acc)
    | '\\' :: c :: _ => .error (.lexError s!"unknown escape sequence \\{c}")
    | '\\' :: [] => .error (.lexError "unterminated escape in string")
    | c :: rest =>
      if c.toNat < 0x20 then .error (.lexError "unescaped control character in string")
      else lexStringChunkFuel fuel rest (c :: acc)

def lexFuel : Nat → List Char → List LexMode → List Token → Except ParseError (List Token)
  | 0, _, _, _ => .error (.lexError "lexer fuel exhausted")
  | fuel + 1, cs, modes, acc =>
    match cs with
    | [] =>
      match modes with
      | .inInterp :: _ => .error (.lexError "unterminated string interpolation")
      | _ => .ok acc.reverse
    | ' ' :: rest | '\t' :: rest | '\r' :: rest | '\n' :: rest =>
      lexFuel fuel rest modes acc
    | '#' :: rest =>
      lexFuel fuel (skipComment rest) modes acc
    | '"' :: rest =>
      match lexStringChunkFuel (rest.length + 1) rest [] with
      | .ok (.closed s r') => lexFuel fuel r' modes (.str s :: acc)
      | .ok (.interp s r') =>
        lexFuel fuel r' (.inInterp :: modes) (.interpStart :: .strChunk s :: .strStart :: acc)
      | .error e => .error e
    | '?' :: '/' :: '/' :: rest => lexFuel fuel rest modes (.altDestruct :: acc)
    | '/' :: '/' :: '=' :: rest => lexFuel fuel rest modes (.assignOp "//=" :: acc)
    | '/' :: '/' :: rest => lexFuel fuel rest modes (.definedOr :: acc)
    | '|' :: '=' :: rest => lexFuel fuel rest modes (.assignOp "|=" :: acc)
    | '+' :: '=' :: rest => lexFuel fuel rest modes (.assignOp "+=" :: acc)
    | '-' :: '=' :: rest => lexFuel fuel rest modes (.assignOp "-=" :: acc)
    | '*' :: '=' :: rest => lexFuel fuel rest modes (.assignOp "*=" :: acc)
    | '/' :: '=' :: rest => lexFuel fuel rest modes (.assignOp "/=" :: acc)
    | '%' :: '=' :: rest => lexFuel fuel rest modes (.assignOp "%=" :: acc)
    | '=' :: '=' :: rest => lexFuel fuel rest modes (.eq :: acc)
    | '!' :: '=' :: rest => lexFuel fuel rest modes (.neq :: acc)
    | '<' :: '=' :: rest => lexFuel fuel rest modes (.le :: acc)
    | '>' :: '=' :: rest => lexFuel fuel rest modes (.ge :: acc)
    | '.' :: '.' :: rest => lexFuel fuel rest modes (.recDotDot :: acc)
    | '.' :: c :: rest =>
      if isIdentStart c then
        let (tail, r') := takeWhileChars isIdentCont rest
        lexFuel fuel r' modes (.dotField (String.ofList (c :: tail)) :: acc)
      else if isDigit c then
        match parseNumChars ('.' :: c :: rest) with
        | some (n, r') => lexFuel fuel r' modes (.num n :: acc)
        | none => .error (.lexError "invalid number literal")
      else
        lexFuel fuel (c :: rest) modes (.dot :: acc)
    | '.' :: [] => lexFuel fuel [] modes (.dot :: acc)
    | '|' :: rest => lexFuel fuel rest modes (.pipe :: acc)
    | ',' :: rest => lexFuel fuel rest modes (.comma :: acc)
    | ':' :: rest => lexFuel fuel rest modes (.colon :: acc)
    | ';' :: rest => lexFuel fuel rest modes (.semicolon :: acc)
    | '?' :: rest => lexFuel fuel rest modes (.question :: acc)
    | '(' :: rest => lexFuel fuel rest (.inParen :: modes) (.lParen :: acc)
    | ')' :: rest =>
      match modes with
      | .inInterp :: modes' =>
        match lexStringChunkFuel (rest.length + 1) rest [] with
        | .ok (.closed s r') =>
          lexFuel fuel r' modes' (.strEnd :: .strChunk s :: .interpEnd :: acc)
        | .ok (.interp s r') =>
          lexFuel fuel r' (.inInterp :: modes')
            (.interpStart :: .strChunk s :: .interpEnd :: acc)
        | .error e => .error e
      | .inParen :: modes' => lexFuel fuel rest modes' (.rParen :: acc)
      | [] => lexFuel fuel rest [] (.rParen :: acc)
    | '[' :: rest => lexFuel fuel rest modes (.lBracket :: acc)
    | ']' :: rest => lexFuel fuel rest modes (.rBracket :: acc)
    | '{' :: rest => lexFuel fuel rest modes (.lBrace :: acc)
    | '}' :: rest => lexFuel fuel rest modes (.rBrace :: acc)
    | '=' :: rest => lexFuel fuel rest modes (.assignOp "=" :: acc)
    | '<' :: rest => lexFuel fuel rest modes (.lt :: acc)
    | '>' :: rest => lexFuel fuel rest modes (.gt :: acc)
    | '+' :: rest => lexFuel fuel rest modes (.plus :: acc)
    | '-' :: rest => lexFuel fuel rest modes (.minus :: acc)
    | '*' :: rest => lexFuel fuel rest modes (.star :: acc)
    | '/' :: rest => lexFuel fuel rest modes (.slash :: acc)
    | '%' :: rest => lexFuel fuel rest modes (.percent :: acc)
    | '@' :: rest =>
      let (name, r') := takeWhileChars isIdentCont rest
      if name.isEmpty then .error (.lexError "expected format name after '@'")
      else lexFuel fuel r' modes (.format (String.ofList name) :: acc)
    | '$' :: rest =>
      let (name, r') := takeWhileChars isIdentCont rest
      if name.isEmpty then .error (.lexError "expected variable name after '$'")
      else lexFuel fuel r' modes (.var (String.ofList name) :: acc)
    | c :: rest =>
      if isDigit c then
        match parseNumChars (c :: rest) with
        | some (n, r') => lexFuel fuel r' modes (.num n :: acc)
        | none => .error (.lexError "invalid number literal")
      else if isIdentStart c then
        let (tail, r') := takeWhileChars isIdentCont rest
        let name := String.ofList (c :: tail)
        if jqKeywords.contains name then
          lexFuel fuel r' modes (.kw name :: acc)
        else
          lexFuel fuel r' modes (.ident name :: acc)
      else
        .error (.lexError s!"unexpected character '{c}'")

/-- Tokenize a `jq` 1.8.1 query source string. -/
def tokenize (src : String) : Except ParseError (List Token) :=
  let cs := src.toList
  lexFuel (cs.length + 1) cs [] []

/-! ## Recursive-descent parser (exact `jq` 1.8.1 precedence) -/

abbrev PRes (A : Type) := Except ParseError (A × List Token)

def parseCmpOp : Token → Option BinOp
  | .eq => some .eq
  | .neq => some .neq
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | _ => none

mutual
  /-- Entry point for `Query`: handles `def` function definitions, right-associative `|`,
  and rejects unsupported top-level statements (`module`, `import`, `include`, `label`). -/
  def parseQuery : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match toks with
      | .kw "def" :: rest => parseFuncDef fuel rest
      | .kw "label" :: .var name :: .pipe :: rest =>
        match parseQuery fuel rest with
        | .error e => .error e
        | .ok (body, rest') => .ok (.label name body, rest')
      | .kw "label" :: _ => .error (.syntaxError "expected '$name |' after 'label'")
      | .kw "module" :: _ => .error (.unsupported "module directive")
      | .kw "import" :: _ => .error (.unsupported "import directive")
      | .kw "include" :: _ => .error (.unsupported "include directive")
      | _ =>
        match parseComma fuel toks with
        | .error e => .error e
        | .ok (lhs, .pipe :: rest) =>
          match parseQuery fuel rest with
          | .error e => .error e
          | .ok (rhs, rest') => .ok (.pipe lhs rhs, rest')
        | .ok (lhs, rest) => .ok (lhs, rest)

  /-- Parse `def IDENT [(Params)] : Query ; Query`. -/
  def parseFuncDef : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, .ident name :: .colon :: rest =>
      match parseQuery fuel rest with
      | .error e => .error e
      | .ok (body, .semicolon :: rest') =>
        match parseQuery fuel rest' with
        | .error e => .error e
        | .ok (cont, rest'') => .ok (.defFunc name [] body cont, rest'')
      | .ok (_, _) => .error (.syntaxError "expected ';' after def body")
    | fuel + 1, .ident name :: .lParen :: rest =>
      match parseParams fuel rest with
      | .error e => .error e
      | .ok (params, .rParen :: .colon :: rest1) =>
        match parseQuery fuel rest1 with
        | .error e => .error e
        | .ok (body, .semicolon :: rest2) =>
          match parseQuery fuel rest2 with
          | .error e => .error e
          | .ok (cont, rest3) => .ok (.defFunc name params body cont, rest3)
        | .ok (_, _) => .error (.syntaxError "expected ';' after def body")
      | .ok (_, _) => .error (.syntaxError "expected '):' after def parameters")
    | _, _ => .error (.syntaxError "expected function name after 'def'")

  /-- Parse semicolon-separated formal parameters `Param (';' Param)*`. -/
  def parseParams : Nat → List Token → PRes (List Param)
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, .ident name :: .semicolon :: rest =>
      match parseParams fuel rest with
      | .error e => .error e
      | .ok (more, rest') => .ok (.filter name :: more, rest')
    | fuel + 1, .var name :: .semicolon :: rest =>
      match parseParams fuel rest with
      | .error e => .error e
      | .ok (more, rest') => .ok (.val name :: more, rest')
    | _, .ident name :: rest => .ok ([.filter name], rest)
    | _, .var name :: rest => .ok ([.val name], rest)
    | _, _ => .error (.syntaxError "expected parameter name in def")

  /-- Left-associative `,` (binds tighter than `|` in `jq`). -/
  def parseComma : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseAs fuel toks with
      | .error e => .error e
      | .ok (first, rest) => parseCommaTail fuel first rest

  def parseCommaTail : Nat → Expr → List Token → PRes Expr
    | 0, _, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, lhs, .comma :: rest =>
      match parseAs fuel rest with
      | .error e => .error e
      | .ok (rhs, rest') => parseCommaTail fuel (.comma lhs rhs) rest'
    | _, lhs, rest => .ok (lhs, rest)

  /-- `Expr "as" Patterns '|' Query` (lexical variable binding & destructuring). -/
  def parseAs : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseDefinedOr fuel toks with
      | .error e => .error e
      | .ok (lhs, .kw "as" :: rest) =>
        match parsePatterns fuel rest with
        | .error e => .error e
        | .ok (pats, .pipe :: bodyToks) =>
          match parseQuery fuel bodyToks with
          | .error e => .error e
          | .ok (body, rest') => .ok (.bind lhs pats body, rest')
        | .ok (_, _) => .error (.syntaxError "expected '|' after 'as' pattern")
      | .ok (lhs, rest) => .ok (lhs, rest)

  /-- Parse `?//`-separated alternative destructuring patterns `P1 ?// P2 ...`. -/
  def parsePatterns : Nat → List Token → PRes (List (Pattern Expr))
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parsePattern fuel toks with
      | .error e => .error e
      | .ok (p, .altDestruct :: rest) =>
        match parsePatterns fuel rest with
        | .error e => .error e
        | .ok (more, rest') => .ok (p :: more, rest')
      | .ok (p, rest) => .ok ([p], rest)

  /-- Parse one destructuring pattern: `$x`, `[p1, p2]`, or `{ ... }`. -/
  def parsePattern : Nat → List Token → PRes (Pattern Expr)
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match toks with
      | .var name :: rest => .ok (.var name, rest)
      | .lBracket :: rest =>
        match parseArrayPats fuel rest with
        | .error e => .error e
        | .ok (ps, .rBracket :: rest') => .ok (.array ps, rest')
        | .ok (_, _) => .error (.syntaxError "expected ']' in array pattern")
      | .lBrace :: rest =>
        match parseObjPats fuel rest with
        | .error e => .error e
        | .ok (es, .rBrace :: rest') => .ok (.object es, rest')
        | .ok (_, _) => .error (.syntaxError "expected '}' in object pattern")
      | _ => .error (.syntaxError "expected destructuring pattern")

  def parseArrayPats : Nat → List Token → PRes (List (Pattern Expr))
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parsePattern fuel toks with
      | .error e => .error e
      | .ok (p, .comma :: rest) =>
        match parseArrayPats fuel rest with
        | .error e => .error e
        | .ok (more, rest') => .ok (p :: more, rest')
      | .ok (p, rest) => .ok ([p], rest)

  def parseObjPats : Nat → List Token → PRes (List (PatObjEntry Expr (Pattern Expr)))
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseObjPat fuel toks with
      | .error e => .error e
      | .ok (e, .comma :: rest) =>
        match parseObjPats fuel rest with
        | .error e => .error e
        | .ok (more, rest') => .ok (e :: more, rest')
      | .ok (e, rest) => .ok ([e], rest)

  def parseObjPat : Nat → List Token → PRes (PatObjEntry Expr (Pattern Expr))
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match toks with
      | .var name :: .colon :: rest =>
        match parsePattern fuel rest with
        | .error e => .error e
        | .ok (p, rest') => .ok (.bindVar name (some p), rest')
      | .var name :: rest =>
        .ok (.bindVar name none, rest)
      | .ident k :: .colon :: rest =>
        match parsePattern fuel rest with
        | .error e => .error e
        | .ok (p, rest') => .ok (.field (.lit k) p, rest')
      | .kw k :: .colon :: rest =>
        match parsePattern fuel rest with
        | .error e => .error e
        | .ok (p, rest') => .ok (.field (.lit k) p, rest')
      | .str k :: .colon :: rest =>
        match parsePattern fuel rest with
        | .error e => .error e
        | .ok (p, rest') => .ok (.field (.lit k) p, rest')
      | .lParen :: rest =>
        match parseQuery fuel rest with
        | .error e => .error e
        | .ok (kExpr, .rParen :: .colon :: rest') =>
          match parsePattern fuel rest' with
          | .error e => .error e
          | .ok (p, rest'') => .ok (.field (.expr kExpr) p, rest'')
        | .ok (_, _) => .error (.syntaxError "expected '):' after computed key in object pattern")
      | _ => .error (.syntaxError "invalid object pattern entry")

  /-- `DictExpr` (object value): allows `|` and `Expr`, NOT top-level `,` (which separates pairs). -/
  def parseDictExpr : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseDefinedOr fuel toks with
      | .error e => .error e
      | .ok (lhs, .pipe :: rest) =>
        match parseDictExpr fuel rest with
        | .error e => .error e
        | .ok (rhs, rest') => .ok (.pipe lhs rhs, rest')
      | .ok (lhs, rest) => .ok (lhs, rest)

  /-- Right-associative `//` (defined-or, lower precedence than assignment operators). -/
  def parseDefinedOr : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseAssign fuel toks with
      | .error e => .error e
      | .ok (lhs, .definedOr :: rest) =>
        match parseDefinedOr fuel rest with
        | .error e => .error e
        | .ok (rhs, rest') => .ok (.definedOr lhs rhs, rest')
      | .ok (lhs, rest) => .ok (lhs, rest)

  /-- Non-associative update/assignment operators (`|=`, `=`, `+=`, `-=`, `*=`, `//=`).
  `/=` and `%=` remain explicitly unsupported. -/
  def parseAssign : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseOr fuel toks with
      | .error e => .error e
      | .ok (lhs, .assignOp "|=" :: rest) =>
        match parseOr fuel rest with
        | .error e => .error e
        | .ok (rhs, rest') => .ok (.update .pipe lhs rhs, rest')
      | .ok (lhs, .assignOp "=" :: rest) =>
        match parseOr fuel rest with
        | .error e => .error e
        | .ok (rhs, rest') => .ok (.update .set lhs rhs, rest')
      | .ok (lhs, .assignOp "+=" :: rest) =>
        match parseOr fuel rest with
        | .error e => .error e
        | .ok (rhs, rest') => .ok (.update .add lhs rhs, rest')
      | .ok (lhs, .assignOp "-=" :: rest) =>
        match parseOr fuel rest with
        | .error e => .error e
        | .ok (rhs, rest') => .ok (.update .sub lhs rhs, rest')
      | .ok (lhs, .assignOp "*=" :: rest) =>
        match parseOr fuel rest with
        | .error e => .error e
        | .ok (rhs, rest') => .ok (.update .mul lhs rhs, rest')
      | .ok (lhs, .assignOp "/=" :: rest) =>
        match parseOr fuel rest with
        | .error e => .error e
        | .ok (rhs, rest') => .ok (.update .div lhs rhs, rest')
      | .ok (lhs, .assignOp "%=" :: rest) =>
        match parseOr fuel rest with
        | .error e => .error e
        | .ok (rhs, rest') => .ok (.update .mod lhs rhs, rest')
      | .ok (lhs, .assignOp "//=" :: rest) =>
        match parseOr fuel rest with
        | .error e => .error e
        | .ok (rhs, rest') => .ok (.update .definedOr lhs rhs, rest')
      | .ok (_, .assignOp op :: _) => .error (.unsupported s!"update/assignment operator ({op})")
      | .ok (lhs, rest) => .ok (lhs, rest)

  /-- Left-associative `or`. -/
  def parseOr : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseAnd fuel toks with
      | .error e => .error e
      | .ok (first, rest) => parseOrTail fuel first rest

  def parseOrTail : Nat → Expr → List Token → PRes Expr
    | 0, _, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, lhs, .kw "or" :: rest =>
      match parseAnd fuel rest with
      | .error e => .error e
      | .ok (rhs, rest') => parseOrTail fuel (.binOp .or lhs rhs) rest'
    | _, lhs, rest => .ok (lhs, rest)

  /-- Left-associative `and`. -/
  def parseAnd : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseCmp fuel toks with
      | .error e => .error e
      | .ok (first, rest) => parseAndTail fuel first rest

  def parseAndTail : Nat → Expr → List Token → PRes Expr
    | 0, _, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, lhs, .kw "and" :: rest =>
      match parseCmp fuel rest with
      | .error e => .error e
      | .ok (rhs, rest') => parseAndTail fuel (.binOp .and lhs rhs) rest'
    | _, lhs, rest => .ok (lhs, rest)

  /-- Non-associative comparisons `==`, `!=`, `<`, `<=`, `>`, `>=`. -/
  def parseCmp : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseAdd fuel toks with
      | .error e => .error e
      | .ok (lhs, tok :: rest) =>
        match parseCmpOp tok with
        | some op =>
          match parseAdd fuel rest with
          | .error e => .error e
          | .ok (rhs, rest') => .ok (.binOp op lhs rhs, rest')
        | none => .ok (lhs, tok :: rest)
      | .ok (lhs, []) => .ok (lhs, [])

  /-- Left-associative `+` and `-`. -/
  def parseAdd : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseMul fuel toks with
      | .error e => .error e
      | .ok (first, rest) => parseAddTail fuel first rest

  def parseAddTail : Nat → Expr → List Token → PRes Expr
    | 0, _, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, lhs, .plus :: rest =>
      match parseMul fuel rest with
      | .error e => .error e
      | .ok (rhs, rest') => parseAddTail fuel (.binOp .add lhs rhs) rest'
    | fuel + 1, lhs, .minus :: rest =>
      match parseMul fuel rest with
      | .error e => .error e
      | .ok (rhs, rest') => parseAddTail fuel (.binOp .sub lhs rhs) rest'
    | _, lhs, rest => .ok (lhs, rest)

  /-- Left-associative `*` (`/` and `%` explicitly rejected as unsupported in this slice). -/
  def parseMul : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseUnary fuel toks with
      | .error e => .error e
      | .ok (first, rest) => parseMulTail fuel first rest

  def parseMulTail : Nat → Expr → List Token → PRes Expr
    | 0, _, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, lhs, .star :: rest =>
      match parseUnary fuel rest with
      | .error e => .error e
      | .ok (rhs, rest') => parseMulTail fuel (.binOp .mul lhs rhs) rest'
    | fuel + 1, lhs, .slash :: rest =>
      match parseUnary fuel rest with
      | .error e => .error e
      | .ok (rhs, rest') => parseMulTail fuel (.binOp .div lhs rhs) rest'
    | fuel + 1, lhs, .percent :: rest =>
      match parseUnary fuel rest with
      | .error e => .error e
      | .ok (rhs, rest') => parseMulTail fuel (.binOp .mod lhs rhs) rest'
    | _, lhs, rest => .ok (lhs, rest)

  /-- Unary `- Term` (matches `jq`'s `'-' Term`). -/
  def parseUnary : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, .minus :: rest =>
      match parsePostfix fuel rest with
      | .error e => .error e
      | .ok (inner, rest') => .ok (.neg inner, rest')
    | fuel + 1, toks => parsePostfix fuel toks

  /-- Postfix term chaining: `.foo`, `."foo"`, `[q]`, `[]`, `[a:b]`, and `?`. -/
  def parsePostfix : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseAtom fuel toks with
      | .error e => .error e
      | .ok (base, rest) => parsePostfixTail fuel base rest

  def parsePostfixTail : Nat → Expr → List Token → PRes Expr
    | 0, _, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, base, .dotField name :: .question :: rest =>
      parsePostfixTail fuel (.field base name true) rest
    | fuel + 1, base, .dotField name :: rest =>
      parsePostfixTail fuel (.field base name false) rest
    | fuel + 1, base, .dot :: .str name :: .question :: rest =>
      parsePostfixTail fuel (.field base name true) rest
    | fuel + 1, base, .dot :: .str name :: rest =>
      parsePostfixTail fuel (.field base name false) rest
    | fuel + 1, base, .dot :: .lBracket :: rest =>
      parseBracketSuffix fuel base rest
    | fuel + 1, base, .lBracket :: rest =>
      parseBracketSuffix fuel base rest
    | fuel + 1, base, .question :: rest =>
      parsePostfixTail fuel (.optional base) rest
    | _, base, rest => .ok (base, rest)

  /-- Parse `[...]`, `[]`, `[a:b]`, `[a:]`, `[:b]` and optional trailing `?`. -/
  def parseBracketSuffix : Nat → Expr → List Token → PRes Expr
    | 0, _, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, base, .rBracket :: .question :: rest =>
      parsePostfixTail fuel (.iter base true) rest
    | fuel + 1, base, .rBracket :: rest =>
      parsePostfixTail fuel (.iter base false) rest
    | fuel + 1, base, .colon :: rest =>
      match parseQuery fuel rest with
      | .error e => .error e
      | .ok (stopExpr, .rBracket :: .question :: rest') =>
        parsePostfixTail fuel (.slice base none (some stopExpr) true) rest'
      | .ok (stopExpr, .rBracket :: rest') =>
        parsePostfixTail fuel (.slice base none (some stopExpr) false) rest'
      | .ok (_, _) => .error (.syntaxError "expected ']' after slice")
    | fuel + 1, base, toks =>
      match parseQuery fuel toks with
      | .error e => .error e
      | .ok (e1, .colon :: .rBracket :: .question :: rest') =>
        parsePostfixTail fuel (.slice base (some e1) none true) rest'
      | .ok (e1, .colon :: .rBracket :: rest') =>
        parsePostfixTail fuel (.slice base (some e1) none false) rest'
      | .ok (e1, .colon :: rest') =>
        match parseQuery fuel rest' with
        | .error e => .error e
        | .ok (e2, .rBracket :: .question :: rest'') =>
          parsePostfixTail fuel (.slice base (some e1) (some e2) true) rest''
        | .ok (e2, .rBracket :: rest'') =>
          parsePostfixTail fuel (.slice base (some e1) (some e2) false) rest''
        | .ok (_, _) => .error (.syntaxError "expected ']' after slice")
      | .ok (e1, .rBracket :: .question :: rest') =>
        parsePostfixTail fuel (.index base e1 true) rest'
      | .ok (e1, .rBracket :: rest') =>
        parsePostfixTail fuel (.index base e1 false) rest'
      | .ok (_, _) => .error (.syntaxError "expected ']' or ':' after index expression")

  /-- Primary terms. -/
  def parseAtom : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match toks with
      | [] => .error (.syntaxError "unexpected end of input")
      | .dotField name :: .question :: rest => .ok (.field .identity name true, rest)
      | .dotField name :: rest => .ok (.field .identity name false, rest)
      | .dot :: .str name :: .question :: rest => .ok (.field .identity name true, rest)
      | .dot :: .str name :: rest => .ok (.field .identity name false, rest)
      | .dot :: rest => .ok (.identity, rest)
      | .recDotDot :: rest => .ok (.builtin "recurse" [], rest)
      | .format _ :: .str s :: rest => .ok (.lit (.string s), rest)
      | .format name :: .strStart :: rest => parseInterpString fuel name rest
      | .format name :: rest => .ok (.builtin ("@" ++ name) [], rest)
      | .num n :: rest => .ok (.lit (.number n), rest)
      | .str s :: rest => .ok (.lit (.string s), rest)
      | .strStart :: rest => parseInterpString fuel "text" rest
      | .var "__loc__" :: _ => .error (.unsupported "$__loc__")
      | .var name :: rest => .ok (.var name, rest)
      | .lParen :: rest =>
        match parseQuery fuel rest with
        | .error e => .error e
        | .ok (e, .rParen :: rest') => .ok (e, rest')
        | .ok (_, _) => .error (.syntaxError "expected ')'")
      | .lBracket :: .rBracket :: rest => .ok (.array none, rest)
      | .lBracket :: rest =>
        match parseQuery fuel rest with
        | .error e => .error e
        | .ok (e, .rBracket :: rest') => .ok (.array (some e), rest')
        | .ok (_, _) => .error (.syntaxError "expected ']'")
      | .lBrace :: .rBrace :: rest => .ok (.object [], rest)
      | .lBrace :: rest =>
        match parseDictPairs fuel rest with
        | .error e => .error e
        | .ok (entries, .rBrace :: rest') => .ok (.object entries, rest')
        | .ok (_, _) => .error (.syntaxError "expected '}'")
      | .kw "if" :: rest => parseIf fuel rest
      | .kw "try" :: rest =>
        match parseDefinedOr fuel rest with
        | .error e => .error e
        | .ok (body, .kw "catch" :: rest') =>
          match parseDefinedOr fuel rest' with
          | .error e => .error e
          | .ok (handler, rest'') => .ok (.tryCatch body (some handler), rest'')
        | .ok (body, rest') => .ok (.tryCatch body none, rest')
      | .kw "reduce" :: rest => parseReduce fuel rest
      | .kw "foreach" :: rest => parseForeach fuel rest
      | .kw "break" :: .var name :: rest => .ok (.breakLabel name, rest)
      | .kw "break" :: _ => .error (.syntaxError "break requires a label to break to")
      | .ident "null" :: rest => .ok (.lit .null, rest)
      | .ident "true" :: rest => .ok (.lit (.bool true), rest)
      | .ident "false" :: rest => .ok (.lit (.bool false), rest)
      | .ident "empty" :: rest => .ok (.empty, rest)
      | .ident name :: .lParen :: rest =>
        match parseCallArgs fuel rest with
        | .error e => .error e
        | .ok (args, .rParen :: rest') =>
          if name == "select" then
            match args with
            | [pred] => .ok (.select pred, rest')
            | _ => .error (.syntaxError "select expects 1 argument")
          else
            .ok (.builtin name args, rest')
        | .ok (_, _) => .error (.syntaxError "expected ')' after arguments")
      | .ident name :: rest => .ok (.builtin name [], rest)
      | tok :: _ => .error (.syntaxError s!"unexpected token {repr tok}")

  /-- Parse an interpolated string `"a\(q1)b\(q2)c"` with format prefix `fmt` (default `"text"`).
  Desugars to `+` concatenation with `q | @fmt`, matching `jq` 1.8.1 `src/parser.y`. -/
  def parseInterpString : Nat → String → List Token → PRes Expr
    | 0, _, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, fmt, .strChunk s :: rest =>
      parseInterpTail fuel fmt (if s.isEmpty then none else some (.lit (.string s))) rest
    | _, _, _ => .error (.syntaxError "expected string chunk in interpolated string")

  def parseInterpTail : Nat → String → Option Expr → List Token → PRes Expr
    | 0, _, _, _ => .error (.syntaxError "parser recursion limit exceeded")
    | _, _, acc?, .strEnd :: rest =>
      .ok (acc?.getD (.lit (.string "")), rest)
    | fuel + 1, fmt, acc?, .strChunk s :: rest =>
      let acc'? :=
        if s.isEmpty then acc?
        else
          match acc? with
          | none => some (.lit (.string s))
          | some a => some (.binOp .add a (.lit (.string s)))
      parseInterpTail fuel fmt acc'? rest
    | fuel + 1, fmt, acc?, .interpStart :: rest =>
      match parseQuery fuel rest with
      | .error e => .error e
      | .ok (q, .interpEnd :: rest') =>
        let formatted := Expr.pipe q (.builtin ("@" ++ fmt) [])
        let acc'? :=
          match acc? with
          | none => some formatted
          | some a => some (.binOp .add a formatted)
        parseInterpTail fuel fmt acc'? rest'
      | .ok (_, _) => .error (.syntaxError "expected ')' closing string interpolation")
    | _, _, _, _ => .error (.syntaxError "unexpected token in interpolated string")

  /-- Parse `reduce Expr as Patterns ( Query ; Query )`. -/
  def parseReduce : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseDefinedOr fuel toks with
      | .error e => .error e
      | .ok (src, .kw "as" :: rest1) =>
        match parsePatterns fuel rest1 with
        | .error e => .error e
        | .ok (pats, .lParen :: rest2) =>
          match parseQuery fuel rest2 with
          | .error e => .error e
          | .ok (init, .semicolon :: rest3) =>
            match parseQuery fuel rest3 with
            | .error e => .error e
            | .ok (upd, .rParen :: rest4) => .ok (.reduce src pats init upd, rest4)
            | .ok (_, _) => .error (.syntaxError "expected ')' after reduce update expression")
          | .ok (_, _) => .error (.syntaxError "expected ';' after reduce init expression")
        | .ok (_, _) => .error (.syntaxError "expected '(' after reduce pattern")
      | .ok (_, _) => .error (.syntaxError "expected 'as' in reduce expression")

  /-- Parse `foreach Expr as Patterns ( Query ; Query [; Query] )`. -/
  def parseForeach : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseDefinedOr fuel toks with
      | .error e => .error e
      | .ok (src, .kw "as" :: rest1) =>
        match parsePatterns fuel rest1 with
        | .error e => .error e
        | .ok (pats, .lParen :: rest2) =>
          match parseQuery fuel rest2 with
          | .error e => .error e
          | .ok (init, .semicolon :: rest3) =>
            match parseQuery fuel rest3 with
            | .error e => .error e
            | .ok (upd, .rParen :: rest4) => .ok (.foreach src pats init upd none, rest4)
            | .ok (upd, .semicolon :: rest4) =>
              match parseQuery fuel rest4 with
              | .error e => .error e
              | .ok (ext, .rParen :: rest5) => .ok (.foreach src pats init upd (some ext), rest5)
              | .ok (_, _) => .error (.syntaxError "expected ')' after foreach extract expression")
            | .ok (_, _) => .error (.syntaxError "expected ';' or ')' after foreach update expression")
          | .ok (_, _) => .error (.syntaxError "expected ';' after foreach init expression")
        | .ok (_, _) => .error (.syntaxError "expected '(' after foreach pattern")
      | .ok (_, _) => .error (.syntaxError "expected 'as' in foreach expression")

  /-- Parse semicolon-separated function call arguments `f(a; b)`. -/
  def parseCallArgs : Nat → List Token → PRes (List Expr)
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseQuery fuel toks with
      | .error e => .error e
      | .ok (arg, .semicolon :: rest) =>
        match parseCallArgs fuel rest with
        | .error e => .error e
        | .ok (more, rest') => .ok (arg :: more, rest')
      | .ok (arg, rest) => .ok ([arg], rest)

  /-- Parse `if C then T (elif C2 then T2)* (else E)? end`. -/
  def parseIf : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseQuery fuel toks with
      | .error e => .error e
      | .ok (c, .kw "then" :: rest) =>
        match parseQuery fuel rest with
        | .error e => .error e
        | .ok (t, rest') =>
          match parseElseBody fuel rest' with
          | .error e => .error e
          | .ok (e, rest'') => .ok (.cond c t e, rest'')
      | .ok (_, _) => .error (.syntaxError "expected 'then' in if expression")

  def parseElseBody : Nat → List Token → PRes Expr
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, .kw "elif" :: rest => parseIf fuel rest
    | fuel + 1, .kw "else" :: rest =>
      match parseQuery fuel rest with
      | .error e => .error e
      | .ok (e, .kw "end" :: rest') => .ok (e, rest')
      | .ok (_, _) => .error (.syntaxError "expected 'end' after else branch")
    | _, .kw "end" :: rest => .ok (.identity, rest)
    | _, _ => .error (.syntaxError "expected 'elif', 'else', or 'end'")

  /-- Parse comma-separated object constructor entries `{ k: v, a, (e): v }`. -/
  def parseDictPairs : Nat → List Token → PRes (List (ObjEntry Expr))
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match parseDictPair fuel toks with
      | .error e => .error e
      | .ok (entry, .comma :: rest) =>
        match parseDictPairs fuel rest with
        | .error e => .error e
        | .ok (more, rest') => .ok (entry :: more, rest')
      | .ok (entry, rest) => .ok ([entry], rest)

  def parseDictPair : Nat → List Token → PRes (ObjEntry Expr)
    | 0, _ => .error (.syntaxError "parser recursion limit exceeded")
    | fuel + 1, toks =>
      match toks with
      | .ident k :: .colon :: rest =>
        match parseDictExpr fuel rest with
        | .error e => .error e
        | .ok (v, rest') => .ok (⟨.lit k, v⟩, rest')
      | .kw k :: .colon :: rest =>
        match parseDictExpr fuel rest with
        | .error e => .error e
        | .ok (v, rest') => .ok (⟨.lit k, v⟩, rest')
      | .str k :: .colon :: rest =>
        match parseDictExpr fuel rest with
        | .error e => .error e
        | .ok (v, rest') => .ok (⟨.lit k, v⟩, rest')
      | .var k :: .colon :: rest =>
        match parseDictExpr fuel rest with
        | .error e => .error e
        | .ok (v, rest') => .ok (⟨.expr (.var k), v⟩, rest')
      | .ident k :: rest =>
        .ok (⟨.lit k, .field .identity k false⟩, rest)
      | .kw k :: rest =>
        .ok (⟨.lit k, .field .identity k false⟩, rest)
      | .str k :: rest =>
        .ok (⟨.lit k, .field .identity k false⟩, rest)
      | .var k :: rest =>
        .ok (⟨.lit k, .var k⟩, rest)
      | .lParen :: rest =>
        match parseQuery fuel rest with
        | .error e => .error e
        | .ok (kExpr, .rParen :: .colon :: rest') =>
          match parseDictExpr fuel rest' with
          | .error e => .error e
          | .ok (v, rest'') => .ok (⟨.expr kExpr, v⟩, rest'')
        | .ok (_, _) => .error (.syntaxError "expected '):' after computed object key")
      | _ => .error (.syntaxError "invalid object entry")
end

/-- Parse a `jq` 1.8.1 query source string into an `Expr`. -/
def parse (src : String) : Except ParseError Expr := do
  let toks ← tokenize src
  if toks.isEmpty then
    .error (.syntaxError "empty filter")
  else
    let fuel := toks.length * 16 + 64
    let (expr, rest) ← parseQuery fuel toks
    match rest with
    | [] => .ok expr
    | tok :: _ => .error (.syntaxError s!"unexpected trailing token {repr tok}")

/-! ## Operational semantics (`EvalError`, `Outcome`, `Env`, `eval`) -/

/-- Runtime evaluation errors. -/
inductive EvalError where
  | typeError (msg : String)
  | unboundVar (name : String)
  | unknownBuiltin (name : String) (arity : Nat)
  | callDepthExceeded (name : String) (arity : Nat)
  | breakLabel (name : String)
  | inputEof
  | inputParseError (msg : String)
  | userError (msg : String)
deriving DecidableEq, Repr, Inhabited

/-- Render an `EvalError` as a human-readable diagnostic string. -/
def EvalError.render : EvalError → String
  | .typeError m => m
  | .unboundVar v => s!"${v} is not defined"
  | .unknownBuiltin n k => s!"{n}/{k} is not defined"
  | .callDepthExceeded n k => s!"{n}/{k}: call depth limit exceeded"
  | .breakLabel n => s!"$*label-{n} is not defined"
  | .inputEof => "break"
  | .inputParseError m => m
  | .userError m => m

/-- Ordered stream of outputs produced by evaluating a `jq` filter, together with an
optional terminating runtime error. Outputs emitted before an error are preserved. -/
structure Outcome (V : Type) where
  outputs : List V := []
  error? : Option EvalError := none
deriving BEq, Repr, Inhabited

namespace Outcome

/-- Successful evaluation producing the given ordered outputs. -/
def ok {V : Type} (xs : List V) : Outcome V :=
  { outputs := xs, error? := none }

/-- Single-value successful output. -/
def pure {V : Type} (x : V) : Outcome V :=
  { outputs := [x], error? := none }

/-- Empty stream (0 outputs, no error). -/
def empty {V : Type} : Outcome V :=
  { outputs := [], error? := none }

/-- Runtime error with no prior outputs. -/
def fail {V : Type} (e : EvalError) : Outcome V :=
  { outputs := [], error? := some e }

/-- Concatenate two outcomes (comma semantics): if the first failed, stop at its error
while keeping its outputs; otherwise append the second's outputs and error. -/
def append {V : Type} (a b : Outcome V) : Outcome V :=
  match a.error? with
  | some e => { outputs := a.outputs, error? := some e }
  | none => { outputs := a.outputs ++ b.outputs, error? := b.error? }

/-- Run `f` on each element of `xs` in order, stopping at the first error while keeping
all outputs produced before that error. -/
def flatMapList {V W : Type} (f : V → Outcome W) : List V → Outcome W
  | [] => Outcome.empty
  | x :: xs => (f x).append (flatMapList f xs)

/-- Pipe composition (`a | f`): feed every output of `a` into `f` in order, then preserve
any terminating error from `a` if all `f` calls succeeded. -/
def bind {V W : Type} (a : Outcome V) (f : V → Outcome W) : Outcome W :=
  let res := flatMapList f a.outputs
  match res.error? with
  | some e => { outputs := res.outputs, error? := some e }
  | none => { outputs := res.outputs, error? := a.error? }

/-- Suppress any terminating error while preserving all outputs produced before it (`e?`). -/
def suppressError {V : Type} (a : Outcome V) : Outcome V :=
  { outputs := a.outputs, error? := none }

end Outcome

/-- Lexical closure for a user-defined `jq` filter (`def f(p1; p2): body; ...`),
capturing variable bindings and enclosing function definitions at its definition site. -/
inductive FuncClosure (V : Type) where
  | mk (name : String) (params : List Param) (body : Expr)
       (capturedVars : List (String × V)) (capturedFuncs : List (FuncClosure V))
deriving Repr

/-- External & lexical bindings (`$name` variables and scoped `def` function closures). -/
structure Env (V : Type) where
  bindings : List (String × V) := []
  funcs : List (FuncClosure V) := []
deriving Repr, Inhabited

namespace Env

/-- Empty variable and function environment. -/
def empty {V : Type} : Env V := { bindings := [], funcs := [] }

/-- Look up a variable by name (first-wins, matching `jq` CLI binding deduplication
and lexical shadowing). -/
def lookup? {V : Type} (env : Env V) (name : String) : Option V :=
  (env.bindings.find? (fun (k, _) => k == name)).map Prod.snd

/-- Prepend a single lexical variable binding (shadows any outer binding of `name`). -/
def bind {V : Type} (env : Env V) (name : String) (val : V) : Env V :=
  { env with bindings := (name, val) :: env.bindings }

/-- Prepend multiple lexical variable bindings (head entries take precedence). -/
def extend {V : Type} (env : Env V) (extra : List (String × V)) : Env V :=
  { env with bindings := extra ++ env.bindings }

/-- Prepend a scoped user-defined function closure capturing `env` (shadows any outer
definition with the same `(name, arity)`). -/
def bindFunc {V : Type} (env : Env V) (name : String) (params : List Param) (body : Expr) :
    Env V :=
  { env with funcs := .mk name params body env.bindings env.funcs :: env.funcs }

/-- Bind a 0-arity call-by-name filter parameter closure capturing `callerEnv`. -/
def bindFilterParam {V : Type} (env : Env V) (name : String) (argExpr : Expr)
    (callerEnv : Env V) : Env V :=
  { env with funcs := .mk name [] argExpr callerEnv.bindings callerEnv.funcs :: env.funcs }

/-- Look up the newest user-defined function matching `(name, arity)`. -/
def lookupFunc? {V : Type} (env : Env V) (name : String) (arity : Nat) :
    Option (FuncClosure V) :=
  env.funcs.find? fun
    | .mk n ps _ _ _ => n == name && ps.length == arity

end Env

/-! ### Helper operations for indexing, slicing, arithmetic, and builtins -/

def evalLiteral {V : Type} [JsonCarrier V] : Literal → V
  | .null => JsonCarrier.mkNull
  | .bool b => JsonCarrier.mkBool b
  | .number n => JsonCarrier.mkNumber n
  | .string s => JsonCarrier.mkString s

def indexField {V : Type} [JsonCarrier V] (target : V) (key : String) (opt : Bool) :
    Outcome V :=
  match JsonCarrier.view target with
  | .null => Outcome.pure JsonCarrier.mkNull
  | .object kvs =>
    match lookupAssoc kvs key with
    | some v => Outcome.pure v
    | none => Outcome.pure JsonCarrier.mkNull
  | _ =>
    if opt then Outcome.empty
    else Outcome.fail (.typeError s!"Cannot index {typeName target} with string \"{key}\"")

def indexInt {V : Type} [JsonCarrier V] (elems : List V) (idx : Int) : V :=
  let len : Int := Int.ofNat elems.length
  let norm := if idx < 0 then len + idx else idx
  if norm < 0 then JsonCarrier.mkNull
  else
    match elems[norm.toNat]? with
    | some v => v
    | none => JsonCarrier.mkNull

def indexByValue {V : Type} [JsonCarrier V] (target idxVal : V) (opt : Bool) :
    Outcome V :=
  match JsonCarrier.view target, JsonCarrier.view idxVal with
  | .null, .string _ | .null, .number _ => Outcome.pure JsonCarrier.mkNull
  | .object _, .string k => indexField target k opt
  | .array elems, .number n => Outcome.pure (indexInt elems (Num.truncInt n))
  | _, _ =>
    if opt then Outcome.empty
    else Outcome.fail (.typeError s!"Cannot index {typeName target} with {typeName idxVal}")

def clampSliceBound (len : Nat) (idx : Int) : Nat :=
  let n : Int := Int.ofNat len
  let norm := if idx < 0 then n + idx else idx
  if norm ≤ 0 then 0
  else if norm ≥ n then len
  else norm.toNat

def sliceList {A : Type} (xs : List A) (lo hi : Nat) : List A :=
  if lo ≥ hi then [] else (xs.drop lo).take (hi - lo)

def evalSliceVals {V : Type} [JsonCarrier V]
    (target : V) (startVal? stopVal? : Option V) (opt : Bool) : Outcome V :=
  let parseBound (isStart : Bool) (len : Nat) (v? : Option V) : Except EvalError Nat :=
    match v? with
    | none => .ok (if isStart then 0 else len)
    | some v =>
      match JsonCarrier.view v with
      | .null => .ok (if isStart then 0 else len)
      | .number n =>
        let idx := if isStart then Num.floorInt n else Num.ceilInt n
        .ok (clampSliceBound len idx)
      | _ => .error (.typeError "Start and end indices of a slice must be numbers")
  match JsonCarrier.view target with
  | .null => Outcome.pure JsonCarrier.mkNull
  | .array elems =>
    match parseBound true elems.length startVal?, parseBound false elems.length stopVal? with
    | .ok lo, .ok hi => Outcome.pure (JsonCarrier.mkArray (sliceList elems lo hi))
    | .error e, _ | _, .error e => if opt then Outcome.empty else Outcome.fail e
  | .string s =>
    let cs := s.toList
    match parseBound true cs.length startVal?, parseBound false cs.length stopVal? with
    | .ok lo, .ok hi => Outcome.pure (JsonCarrier.mkString (String.ofList (sliceList cs lo hi)))
    | .error e, _ | _, .error e => if opt then Outcome.empty else Outcome.fail e
  | _ =>
    if opt then Outcome.empty
    else Outcome.fail (.typeError s!"Cannot slice {typeName target}")

def evalIterVal {V : Type} [JsonCarrier V] (target : V) (opt : Bool) : Outcome V :=
  match JsonCarrier.view target with
  | .array elems => Outcome.ok elems
  | .object kvs => Outcome.ok ((normalizeEntries kvs).map Prod.snd)
  | _ =>
    if opt then Outcome.empty
    else Outcome.fail (.typeError s!"Cannot iterate over {typeName target}")

def repeatString (s : String) : Nat → String
  | 0 => ""
  | n + 1 => s ++ repeatString s n

/-- Check whether `prefixCs` is a prefix of `cs`, returning the remaining tail if so. -/
def dropPrefixChars : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | p :: ps, c :: cs => if p == c then dropPrefixChars ps cs else none
  | _ :: _, [] => none

/-- Split `s` on non-empty separator `sep` (matching `jq` 1.8.1 string `/` semantics:
`"" / "," = []`, `"abc" / "" = ["a", "b", "c"]`). -/
def splitStringOn (s sep : String) : List String :=
  if sep.isEmpty then s.toList.map String.singleton
  else if s.isEmpty then []
  else go (s.toList.length + 1) s.toList sep.toList [] []
where
  go : Nat → List Char → List Char → List Char → List String → List String
    | 0, _, _, cur, acc => (String.ofList cur.reverse :: acc).reverse
    | fuel + 1, cs, sepCs, cur, acc =>
      match cs with
      | [] => (String.ofList cur.reverse :: acc).reverse
      | c :: rest =>
        match dropPrefixChars sepCs (c :: rest) with
        | some after => go fuel after sepCs [] (String.ofList cur.reverse :: acc)
        | none => go fuel rest sepCs (c :: cur) acc

def evalBinOpVal {V : Type} [JsonCarrier V] (op : BinOp) (a b : V) : Outcome V :=
  match op with
  | .eq => Outcome.pure (JsonCarrier.mkBool (eqVal a b))
  | .neq => Outcome.pure (JsonCarrier.mkBool (!eqVal a b))
  | .lt => Outcome.pure (JsonCarrier.mkBool (compareVal a b == .lt))
  | .le => Outcome.pure (JsonCarrier.mkBool (compareVal a b != .gt))
  | .gt => Outcome.pure (JsonCarrier.mkBool (compareVal a b == .gt))
  | .ge => Outcome.pure (JsonCarrier.mkBool (compareVal a b != .lt))
  | .add =>
    match JsonCarrier.view a, JsonCarrier.view b with
    | .null, _ => Outcome.pure b
    | _, .null => Outcome.pure a
    | .number x, .number y => Outcome.pure (JsonCarrier.mkNumber (Num.add x y))
    | .string x, .string y => Outcome.pure (JsonCarrier.mkString (x ++ y))
    | .array xs, .array ys => Outcome.pure (JsonCarrier.mkArray (xs ++ ys))
    | .object xs, .object ys =>
      Outcome.pure (JsonCarrier.mkObject (normalizeEntries (xs ++ ys)))
    | _, _ =>
      Outcome.fail (.typeError s!"{typeName a} and {typeName b} cannot be added")
  | .sub =>
    match JsonCarrier.view a, JsonCarrier.view b with
    | .number x, .number y => Outcome.pure (JsonCarrier.mkNumber (Num.sub x y))
    | .array xs, .array ys =>
      Outcome.pure (JsonCarrier.mkArray (xs.filter fun x => !(ys.any (eqVal x))))
    | _, _ =>
      Outcome.fail (.typeError s!"{typeName a} and {typeName b} cannot be subtracted")
  | .mul =>
    match JsonCarrier.view a, JsonCarrier.view b with
    | .number x, .number y => Outcome.pure (JsonCarrier.mkNumber (Num.mul x y))
    | .string s, .number n | .number n, .string s =>
      let k := Num.truncInt n
      if k < 0 then Outcome.pure JsonCarrier.mkNull
      else Outcome.pure (JsonCarrier.mkString (repeatString s k.toNat))
    | .object _, .object _ =>
      Outcome.pure (deepMergeFuel defaultValueDepth a b)
    | _, _ =>
      Outcome.fail (.typeError s!"{typeName a} and {typeName b} cannot be multiplied")
  | .div =>
    match JsonCarrier.view a, JsonCarrier.view b with
    | .number x, .number y =>
      match Num.div? x y with
      | some q => Outcome.pure (JsonCarrier.mkNumber q)
      | none =>
        Outcome.fail (.typeError "number and number cannot be divided because the divisor is zero")
    | .string s, .string sep =>
      Outcome.pure (JsonCarrier.mkArray ((splitStringOn s sep).map JsonCarrier.mkString))
    | _, _ =>
      Outcome.fail (.typeError s!"{typeName a} and {typeName b} cannot be divided")
  | .mod =>
    match JsonCarrier.view a, JsonCarrier.view b with
    | .number x, .number y =>
      match Num.mod? x y with
      | some r => Outcome.pure (JsonCarrier.mkNumber r)
      | none =>
        Outcome.fail (.typeError
          "number and number cannot be divided (remainder) because the divisor is zero")
    | _, _ =>
      Outcome.fail (.typeError s!"{typeName a} and {typeName b} cannot be divided (remainder)")
  | .or | .and =>
    -- Handled with short-circuiting directly in `eval`.
    Outcome.pure (JsonCarrier.mkBool false)

/-! ### Format filters (`@text`, `@json`, `@base64`, `@base64d`, `@uri`, `@urid`, `@html`, `@csv`, `@tsv`, `@sh`) -/

def hexDigitUpper (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'A' | 11 => 'B'
  | 12 => 'C' | 13 => 'D' | 14 => 'E' | _ => 'F'

def hexDigitLower (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- Render an exact finite decimal `Num` as a JSON number string. -/
def formatNum (x : Num) : String :=
  if x.mantissa == 0 then "0"
  else
    let sign := if x.mantissa < 0 then "-" else ""
    let digits := toString x.mantissa.natAbs
    if x.exponent ≥ 0 then
      sign ++ digits ++ String.ofList (List.replicate x.exponent.toNat '0')
    else
      let negExp := (-x.exponent).toNat
      let dchars := digits.toList
      if dchars.length ≤ negExp then
        let zeros := List.replicate (negExp - dchars.length) '0'
        sign ++ "0." ++ String.ofList (zeros ++ dchars)
      else
        let splitAt := dchars.length - negExp
        sign ++ String.ofList (dchars.take splitAt) ++ "." ++ String.ofList (dchars.drop splitAt)

/-- Render a JSON-escaped quoted string (`@json`). -/
def formatJsonString (s : String) : String :=
  let escChar (c : Char) : List Char :=
    match c with
    | '"' => ['\\', '"']
    | '\\' => ['\\', '\\']
    | '\n' => ['\\', 'n']
    | '\r' => ['\\', 'r']
    | '\t' => ['\\', 't']
    | c =>
      let n := c.toNat
      if n == 0x08 then ['\\', 'b']
      else if n == 0x0C then ['\\', 'f']
      else if n < 0x20 then
        ['\\', 'u', '0', '0', hexDigitLower (n / 16), hexDigitLower (n % 16)]
      else [c]
  "\"" ++ String.ofList (s.toList.flatMap escChar) ++ "\""

mutual
  /-- Compact JSON serialization bounded by `depth` (used by `@json` and `@text`). -/
  def formatJsonFuel {V : Type} [JsonCarrier V] : Nat → V → String
    | 0, _ => "null"
    | depth + 1, v =>
      match JsonCarrier.view v with
      | .null => "null"
      | .bool true => "true"
      | .bool false => "false"
      | .number n => formatNum n
      | .string s => formatJsonString s
      | .array xs => "[" ++ ",".intercalate (formatJsonListFuel depth xs) ++ "]"
      | .object kvs =>
        "{" ++ ",".intercalate (formatJsonObjFuel depth (normalizeEntries kvs)) ++ "}"

  def formatJsonListFuel {V : Type} [JsonCarrier V] : Nat → List V → List String
    | _, [] => []
    | depth, x :: xs => formatJsonFuel depth x :: formatJsonListFuel depth xs

  def formatJsonObjFuel {V : Type} [JsonCarrier V] : Nat → List (String × V) → List String
    | _, [] => []
    | depth, (k, v) :: rest =>
      (formatJsonString k ++ ":" ++ formatJsonFuel depth v) :: formatJsonObjFuel depth rest
end

/-- Compact JSON serialization (`@json`). -/
def formatJson {V : Type} [JsonCarrier V] (v : V) : String :=
  formatJsonFuel defaultValueDepth v

/-- Text serialization (`@text`): strings pass through unquoted, other values use `@json`. -/
def formatText {V : Type} [JsonCarrier V] (v : V) : String :=
  match JsonCarrier.view v with
  | .string s => s
  | _ => formatJson v

def base64Char (idx : Nat) : Char :=
  let table : Array Char :=
    #['A','B','C','D','E','F','G','H','I','J','K','L','M','N','O','P',
      'Q','R','S','T','U','V','W','X','Y','Z','a','b','c','d','e','f',
      'g','h','i','j','k','l','m','n','o','p','q','r','s','t','u','v',
      'w','x','y','z','0','1','2','3','4','5','6','7','8','9','+','/']
  table.getD (idx % 64) 'A'

def base64Val (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (26 + c.toNat - 'a'.toNat)
  else if '0' ≤ c && c ≤ '9' then some (52 + c.toNat - '0'.toNat)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

/-- Standard RFC 4648 Base64 encoding of a byte list (`@base64`). -/
def base64EncodeBytes : List UInt8 → List Char
  | [] => []
  | [b0] =>
    let n0 := b0.toNat
    [base64Char (n0 / 4), base64Char ((n0 % 4) * 16), '=', '=']
  | [b0, b1] =>
    let n0 := b0.toNat; let n1 := b1.toNat
    [base64Char (n0 / 4), base64Char ((n0 % 4) * 16 + n1 / 16), base64Char ((n1 % 16) * 4), '=']
  | b0 :: b1 :: b2 :: rest =>
    let n0 := b0.toNat; let n1 := b1.toNat; let n2 := b2.toNat
    base64Char (n0 / 4) ::
    base64Char ((n0 % 4) * 16 + n1 / 16) ::
    base64Char ((n1 % 16) * 4 + n2 / 64) ::
    base64Char (n2 % 64) ::
    base64EncodeBytes rest

/-- Standard RFC 4648 Base64 decoding of a character list (`@base64d`). -/
def base64DecodeChars : List Char → Option (List UInt8)
  | [] => some []
  | [c0, c1, '=', '='] => do
    let v0 ← base64Val c0; let v1 ← base64Val c1
    pure [UInt8.ofNat (v0 * 4 + v1 / 16)]
  | [c0, c1, c2, '='] => do
    let v0 ← base64Val c0; let v1 ← base64Val c1; let v2 ← base64Val c2
    pure [UInt8.ofNat (v0 * 4 + v1 / 16), UInt8.ofNat ((v1 % 16) * 16 + v2 / 4)]
  | c0 :: c1 :: c2 :: c3 :: rest => do
    let v0 ← base64Val c0; let v1 ← base64Val c1
    let v2 ← base64Val c2; let v3 ← base64Val c3
    let tail ← base64DecodeChars rest
    pure (UInt8.ofNat (v0 * 4 + v1 / 16) ::
          UInt8.ofNat ((v1 % 16) * 16 + v2 / 4) ::
          UInt8.ofNat ((v2 % 4) * 64 + v3) :: tail)
  | _ => none

def isUriUnreserved (b : UInt8) : Bool :=
  let n := b.toNat
  (0x41 ≤ n && n ≤ 0x5A) || (0x61 ≤ n && n ≤ 0x7A) || (0x30 ≤ n && n ≤ 0x39) ||
  n == 0x2D || n == 0x5F || n == 0x2E || n == 0x7E

/-- RFC 3986 percent-encoding (`@uri`). -/
def uriEncode (s : String) : String :=
  let encByte (b : UInt8) : List Char :=
    if isUriUnreserved b then [Char.ofNat b.toNat]
    else ['%', hexDigitUpper (b.toNat / 16), hexDigitUpper (b.toNat % 16)]
  String.ofList (s.toUTF8.toList.flatMap encByte)

/-- Percent-decoding (`@urid`, strict UTF-8 via `String.fromUTF8?`). -/
def uriDecodeBytes : List Char → Option (List UInt8)
  | [] => some []
  | '%' :: h1 :: h2 :: rest => do
    let v1 ← hexVal h1; let v2 ← hexVal h2
    let tail ← uriDecodeBytes rest
    pure (UInt8.ofNat (v1 * 16 + v2) :: tail)
  | '%' :: _ => none
  | c :: rest => do
    let tail ← uriDecodeBytes rest
    pure ((String.singleton c).toUTF8.toList ++ tail)

/-- HTML entity escaping (`@html`). -/
def htmlEscape (s : String) : String :=
  let esc (c : Char) : List Char :=
    match c with
    | '<' => "&lt;".toList
    | '>' => "&gt;".toList
    | '&' => "&amp;".toList
    | '\'' => "&apos;".toList
    | '"' => "&quot;".toList
    | c => [c]
  String.ofList (s.toList.flatMap esc)

/-- Format a single CSV cell (`@csv`). -/
def formatCsvCell {V : Type} [JsonCarrier V] (v : V) : Except EvalError String :=
  match JsonCarrier.view v with
  | .null => .ok ""
  | .bool true => .ok "true"
  | .bool false => .ok "false"
  | .number n => .ok (formatNum n)
  | .string s =>
    let escaped := String.ofList (s.toList.flatMap fun c => if c == '"' then ['"', '"'] else [c])
    .ok ("\"" ++ escaped ++ "\"")
  | _ => .error (.typeError s!"{typeName v} is not valid in a csv row")

/-- Format a single TSV cell (`@tsv`). -/
def formatTsvCell {V : Type} [JsonCarrier V] (v : V) : Except EvalError String :=
  match JsonCarrier.view v with
  | .null => .ok ""
  | .bool true => .ok "true"
  | .bool false => .ok "false"
  | .number n => .ok (formatNum n)
  | .string s =>
    let esc (c : Char) : List Char :=
      match c with
      | '\t' => ['\\', 't']
      | '\n' => ['\\', 'n']
      | '\r' => ['\\', 'r']
      | '\\' => ['\\', '\\']
      | c => if c.toNat == 0 then ['\\', '0'] else [c]
    .ok (String.ofList (s.toList.flatMap esc))
  | _ => .error (.typeError s!"{typeName v} is not valid in a tsv row")

/-- Format a single shell-escaped scalar (`@sh`). -/
def formatShScalar {V : Type} [JsonCarrier V] (v : V) : Except EvalError String :=
  match JsonCarrier.view v with
  | .null => .ok "null"
  | .bool true => .ok "true"
  | .bool false => .ok "false"
  | .number n => .ok (formatNum n)
  | .string s =>
    let esc (c : Char) : List Char :=
      if c == '\'' then ['\'', '\\', '\'', '\''] else [c]
    .ok ("'" ++ String.ofList (s.toList.flatMap esc) ++ "'")
  | _ => .error (.typeError s!"{typeName v} cannot be escaped for shell")

/-- Evaluate a `@format` filter (`@text`, `@json`, `@base64`, `@base64d`, `@uri`, `@urid`,
`@html`, `@csv`, `@tsv`, `@sh`). -/
def evalFormat {V : Type} [JsonCarrier V] (fmt : String) (v : V) : Outcome V :=
  match fmt with
  | "text" => Outcome.pure (JsonCarrier.mkString (formatText v))
  | "json" => Outcome.pure (JsonCarrier.mkString (formatJson v))
  | "base64" =>
    let bytes := (formatText v).toUTF8.toList
    Outcome.pure (JsonCarrier.mkString (String.ofList (base64EncodeBytes bytes)))
  | "base64d" =>
    match JsonCarrier.view v with
    | .string s =>
      match base64DecodeChars s.toList with
      | none => Outcome.fail (.typeError "string is not valid base64 data")
      | some bytes =>
        match String.fromUTF8? ⟨bytes.toArray⟩ with
        | some decoded => Outcome.pure (JsonCarrier.mkString decoded)
        | none => Outcome.fail (.typeError "base64 decoded bytes are not valid UTF-8")
    | _ => Outcome.fail (.typeError s!"{typeName v} cannot be base64-decoded")
  | "uri" => Outcome.pure (JsonCarrier.mkString (uriEncode (formatText v)))
  | "urid" =>
    match JsonCarrier.view v with
    | .string s =>
      match uriDecodeBytes s.toList with
      | none => Outcome.fail (.typeError "string is not valid URI-encoded data")
      | some bytes =>
        match String.fromUTF8? ⟨bytes.toArray⟩ with
        | some decoded => Outcome.pure (JsonCarrier.mkString decoded)
        | none => Outcome.fail (.typeError "URI-decoded bytes are not valid UTF-8")
    | _ => Outcome.fail (.typeError s!"{typeName v} cannot be URI-decoded")
  | "html" => Outcome.pure (JsonCarrier.mkString (htmlEscape (formatText v)))
  | "csv" =>
    match JsonCarrier.view v with
    | .array xs =>
      match xs.mapM formatCsvCell with
      | .ok cells => Outcome.pure (JsonCarrier.mkString (",".intercalate cells))
      | .error e => Outcome.fail e
    | _ => Outcome.fail (.typeError s!"{typeName v} cannot be csv-formatted, only array")
  | "tsv" =>
    match JsonCarrier.view v with
    | .array xs =>
      match xs.mapM formatTsvCell with
      | .ok cells => Outcome.pure (JsonCarrier.mkString ("\t".intercalate cells))
      | .error e => Outcome.fail e
    | _ => Outcome.fail (.typeError s!"{typeName v} cannot be tsv-formatted, only array")
  | "sh" =>
    match JsonCarrier.view v with
    | .array xs =>
      match xs.mapM formatShScalar with
      | .ok cells => Outcome.pure (JsonCarrier.mkString (" ".intercalate cells))
      | .error e => Outcome.fail e
    | _ =>
      match formatShScalar v with
      | .ok s => Outcome.pure (JsonCarrier.mkString s)
      | .error e => Outcome.fail e
  | other => Outcome.fail (.typeError s!"{other} is not a valid format")

def evalNullaryBuiltin {V : Type} [JsonCarrier V] (name : String) (v : V) : Outcome V :=
  match name.toList with
  | '@' :: fmtChars => evalFormat (String.ofList fmtChars) v
  | _ =>
  match name with
  | "not" => Outcome.pure (JsonCarrier.mkBool (isFalsy v))
  | "type" => Outcome.pure (JsonCarrier.mkString (typeName v))
  | "length" =>
    match JsonCarrier.view v with
    | .null => Outcome.pure (JsonCarrier.mkNumber (Num.ofNat 0))
    | .string s => Outcome.pure (JsonCarrier.mkNumber (Num.ofNat s.length))
    | .array xs => Outcome.pure (JsonCarrier.mkNumber (Num.ofNat xs.length))
    | .object kvs => Outcome.pure (JsonCarrier.mkNumber (Num.ofNat (normalizeEntries kvs).length))
    | .number n => Outcome.pure (JsonCarrier.mkNumber (Num.abs n))
    | .bool _ => Outcome.fail (.typeError "boolean has no length")
  | "keys" =>
    match JsonCarrier.view v with
    | .object kvs =>
      let ks := sortStrings ((normalizeEntries kvs).map Prod.fst)
      Outcome.pure (JsonCarrier.mkArray (ks.map JsonCarrier.mkString))
    | .array xs =>
      let idxs := (List.range xs.length).map fun i => JsonCarrier.mkNumber (Num.ofNat i)
      Outcome.pure (JsonCarrier.mkArray idxs)
    | _ => Outcome.fail (.typeError s!"{typeName v} has no keys")
  | "keys_unsorted" =>
    match JsonCarrier.view v with
    | .object kvs =>
      let ks := (normalizeEntries kvs).map Prod.fst
      Outcome.pure (JsonCarrier.mkArray (ks.map JsonCarrier.mkString))
    | .array xs =>
      let idxs := (List.range xs.length).map fun i => JsonCarrier.mkNumber (Num.ofNat i)
      Outcome.pure (JsonCarrier.mkArray idxs)
    | _ => Outcome.fail (.typeError s!"{typeName v} has no keys")
  | "values" =>
    if match JsonCarrier.view v with | .null => true | _ => false then Outcome.empty
    else Outcome.pure v
  | "reverse" =>
    match JsonCarrier.view v with
    | .array xs => Outcome.pure (JsonCarrier.mkArray xs.reverse)
    | _ => Outcome.fail (.typeError s!"Cannot reverse {typeName v}")
  | "first" =>
    match JsonCarrier.view v with
    | .array (x :: _) => Outcome.pure x
    | .array [] => Outcome.pure JsonCarrier.mkNull
    | _ => Outcome.fail (.typeError s!"Cannot index {typeName v} with number")
  | "last" =>
    match JsonCarrier.view v with
    | .array xs =>
      match xs.getLast? with
      | some x => Outcome.pure x
      | none => Outcome.pure JsonCarrier.mkNull
    | _ => Outcome.fail (.typeError s!"Cannot index {typeName v} with number")
  | "error" =>
    match JsonCarrier.view v with
    | .string s => Outcome.fail (.userError s)
    | _ => Outcome.fail (.userError (typeName v))
  | _ => Outcome.fail (.unknownBuiltin name 0)

/-! ### Main total evaluator (`eval`) -/

/-- Inner environment-list step for `reduce`. -/
def runReduceEnvs {V : Type} [JsonCarrier V]
    (runUpdate : Env V → V → Outcome V) : List (Env V) → V → Outcome V
  | [], acc => Outcome.pure acc
  | env' :: envs, acc =>
    let uRes := runUpdate env' acc
    match uRes.error? with
    | some e => Outcome.fail e
    | none =>
      let acc' := uRes.outputs.getLast?.getD JsonCarrier.mkNull
      runReduceEnvs runUpdate envs acc'

/-- Step loop for `reduce`: folds `items` left-to-right starting at accumulator `acc`,
updating `acc` to the last output of `runUpdate` (or `null` if `runUpdate` yields `empty`). -/
def runReduceLoop {V : Type} [JsonCarrier V]
    (matchPat : V → Outcome (Env V))
    (runUpdate : Env V → V → Outcome V) : List V → V → Outcome V
  | [], acc => Outcome.pure acc
  | u :: rest, acc =>
    let pRes := matchPat u
    match pRes.error? with
    | some e => Outcome.fail e
    | none =>
      (runReduceEnvs runUpdate pRes.outputs acc).bind (runReduceLoop matchPat runUpdate rest)

/-- Inner environment-list step for `foreach`, returning `(emitted, nextAcc)`. -/
def runForeachEnvs {V : Type} [JsonCarrier V]
    (runUpdate : Env V → V → Outcome V)
    (runExtract : Env V → V → Outcome V) : List (Env V) → V → Outcome V × V
  | [], acc => (Outcome.empty, acc)
  | env' :: envs, acc =>
    let uRes := runUpdate env' acc
    let emitted := Outcome.flatMapList (runExtract env') uRes.outputs
    match emitted.error? with
    | some e => ({ outputs := emitted.outputs, error? := some e }, acc)
    | none =>
      match uRes.error? with
      | some e => ({ outputs := emitted.outputs, error? := some e }, acc)
      | none =>
        let acc' := uRes.outputs.getLast?.getD JsonCarrier.mkNull
        let (more, accFinal) := runForeachEnvs runUpdate runExtract envs acc'
        (emitted.append more, accFinal)

/-- Step loop for `foreach`: folds `items` left-to-right starting at accumulator `acc`,
emitting `runExtract env' acc'` for each output `acc'` of `runUpdate` and advancing `acc`
to the last output of `runUpdate` (or `null` if `runUpdate` yields `empty`). -/
def runForeachLoop {V : Type} [JsonCarrier V]
    (matchPat : V → Outcome (Env V))
    (runUpdate : Env V → V → Outcome V)
    (runExtract : Env V → V → Outcome V) : List V → V → Outcome V
  | [], _ => Outcome.empty
  | u :: rest, acc =>
    let pRes := matchPat u
    match pRes.error? with
    | some e => Outcome.fail e
    | none =>
      let (stepOut, acc') := runForeachEnvs runUpdate runExtract pRes.outputs acc
      stepOut.append (runForeachLoop matchPat runUpdate runExtract rest acc')

/-! ### Typed path model (`PathSeg`, `JqPath`, `getPath`, `setPath`, `delPath`, `delPaths`) -/

/-- One typed segment of a `jq` path: field `"a"`, index `0`, or slice `{"start": a, "end": b}`. -/
inductive PathSeg where
  | field (key : String)
  | index (idx : Int)
  | slice (start? stop? : Option Num)
deriving DecidableEq, BEq, Repr, Inhabited

/-- A typed `jq` path. -/
abbrev JqPath := List PathSeg

namespace PathSeg

/-- Encode a `PathSeg` as a JSON string (field), number (index), or `{"start": ..., "end": ...}`
slice object (matching `jq` 1.8.1 `path(.[a:b])`). -/
def toJson {V : Type} [JsonCarrier V] : PathSeg → V
  | .field k => JsonCarrier.mkString k
  | .index i => JsonCarrier.mkNumber (Num.ofInt i)
  | .slice s? e? =>
    let sv := match s? with | some n => JsonCarrier.mkNumber n | none => JsonCarrier.mkNull
    let ev := match e? with | some n => JsonCarrier.mkNumber n | none => JsonCarrier.mkNull
    JsonCarrier.mkObject [("start", sv), ("end", ev)]

/-- Decode a `PathSeg` from a JSON string, number, or `{"start": ..., "end": ...}` slice object.
Matches `jq` 1.8.1: both `"start"` and `"end"` keys must be present (each a number or `null`). -/
def ofJson? {V : Type} [JsonCarrier V] (v : V) : Option PathSeg :=
  match JsonCarrier.view v with
  | .string k => some (.field k)
  | .number n => some (.index (Num.truncInt n))
  | .object kvs =>
    let norm := normalizeEntries kvs
    match lookupAssoc norm "start", lookupAssoc norm "end" with
    | some sv, some ev =>
      let sNum? := match JsonCarrier.view sv with
        | .null => some none
        | .number n => some (some n)
        | _ => none
      let eNum? := match JsonCarrier.view ev with
        | .null => some none
        | .number n => some (some n)
        | _ => none
      match sNum?, eNum? with
      | some s?, some e? => some (.slice s? e?)
      | _, _ => none
    | _, _ => none
  | _ => none

/-- Compare optional `Num` slice bounds (`none` treated as smallest). -/
def cmpOptNum : Option Num → Option Num → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => Num.cmp a b

/-- Compare two path segments (indices < fields < slices; used for reverse-order deletion). -/
def cmp : PathSeg → PathSeg → Ordering
  | .index a, .index b => compare a b
  | .field a, .field b => compare a b
  | .slice s1 e1, .slice s2 e2 =>
    match cmpOptNum s1 s2 with
    | .eq => cmpOptNum e1 e2
    | ord => ord
  | .index _, .field _ => .lt
  | .index _, .slice _ _ => .lt
  | .field _, .index _ => .gt
  | .field _, .slice _ _ => .lt
  | .slice _ _, .index _ => .gt
  | .slice _ _, .field _ => .gt

end PathSeg

/-- Compute clamped `(lo, hi)` slice bounds for a sequence of length `len`, using `floorInt`
for start and `ceilInt` for end (matching `jq` 1.8.1). -/
def sliceBounds (len : Nat) (s? e? : Option Num) : Nat × Nat :=
  let lo := match s? with
    | none => 0
    | some n => clampSliceBound len (Num.floorInt n)
  let hi := match e? with
    | none => len
    | some n => clampSliceBound len (Num.ceilInt n)
  (lo, if hi < lo then lo else hi)

/-- Replace elements in `[lo, hi)` with `replacement`. -/
def spliceList {V : Type} (elems : List V) (lo hi : Nat) (replacement : List V) : List V :=
  elems.take lo ++ replacement ++ elems.drop hi

/-- Encode a typed `JqPath` as a JSON array of path segments. -/
def jqPathToJson {V : Type} [JsonCarrier V] (p : JqPath) : V :=
  JsonCarrier.mkArray (p.map PathSeg.toJson)

/-- Decode a JSON array into a typed `JqPath`. -/
def jqPathOfJson? {V : Type} [JsonCarrier V] (v : V) : Option JqPath :=
  match JsonCarrier.view v with
  | .array xs => xs.mapM PathSeg.ofJson?
  | _ => none

/-- Compare two `JqPath`s lexicographically (for reverse-order deletion). -/
def cmpJqPath : JqPath → JqPath → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match PathSeg.cmp x y with
    | .eq => cmpJqPath xs ys
    | ord => ord

/-- Insert a `JqPath` into a descending-sorted list, dropping exact duplicates. -/
def insertPathDesc (p : JqPath) : List JqPath → List JqPath
  | [] => [p]
  | q :: qs =>
    match cmpJqPath p q with
    | .gt => p :: q :: qs
    | .eq => q :: qs
    | .lt => q :: insertPathDesc p qs

/-- Sort paths descending and deduplicate (so higher array indices are deleted first). -/
def sortPathsDesc : List JqPath → List JqPath
  | [] => []
  | p :: ps => insertPathDesc p (sortPathsDesc ps)

/-- Replace element at `idx` in `elems`, null-padding if `idx ≥ elems.length`. -/
def setListAt {V : Type} [JsonCarrier V] (elems : List V) (idx : Nat) (val : V) : List V :=
  if idx < elems.length then
    elems.set idx val
  else
    elems ++ List.replicate (idx - elems.length) JsonCarrier.mkNull ++ [val]

/-- Remove element at `idx` from `elems` (no-op if out of bounds). -/
def removeListAt {V : Type} : List V → Nat → List V
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: removeListAt xs n

/-- Remove all entries matching `k` from an association list. -/
def removeAssoc {V : Type} (kvs : List (String × V)) (k : String) : List (String × V) :=
  kvs.filter fun (k', _) => k' != k

/-- Read the value at a typed `JqPath` (`getpath`). -/
def getPath {V : Type} [JsonCarrier V] (v : V) : JqPath → Outcome V
  | [] => Outcome.pure v
  | .field k :: rest =>
    (indexField v k false).bind fun child => getPath child rest
  | .index i :: rest =>
    match JsonCarrier.view v with
    | .null => getPath JsonCarrier.mkNull rest
    | .array elems => getPath (indexInt elems i) rest
    | _ => Outcome.fail (.typeError s!"Cannot index {typeName v} with number")
  | .slice s? e? :: rest =>
    match JsonCarrier.view v with
    | .null => getPath JsonCarrier.mkNull rest
    | .array elems =>
      let (lo, hi) := sliceBounds elems.length s? e?
      getPath (JsonCarrier.mkArray (sliceList elems lo hi)) rest
    | .string s =>
      let cs := s.toList
      let (lo, hi) := sliceBounds cs.length s? e?
      getPath (JsonCarrier.mkString (String.ofList (sliceList cs lo hi))) rest
    | _ => Outcome.fail (.typeError s!"Cannot slice {typeName v}")

/-- Set the value at a typed `JqPath` (`setpath`), auto-vivifying `null`, null-padding arrays,
and splicing array slices. String slice updates are rejected matching `jq` 1.8.1. -/
def setPath {V : Type} [JsonCarrier V] (v : V) : JqPath → V → Outcome V
  | [], newVal => Outcome.pure newVal
  | .field k :: rest, newVal =>
    match JsonCarrier.view v with
    | .null =>
      (setPath JsonCarrier.mkNull rest newVal).bind fun child =>
        Outcome.pure (JsonCarrier.mkObject [(k, child)])
    | .object kvs =>
      let norm := normalizeEntries kvs
      let cur := (lookupAssoc norm k).getD JsonCarrier.mkNull
      (setPath cur rest newVal).bind fun child =>
        Outcome.pure (JsonCarrier.mkObject (setAssoc norm k child))
    | _ => Outcome.fail (.typeError s!"Cannot index {typeName v} with string \"{k}\"")
  | .index i :: rest, newVal =>
    match JsonCarrier.view v with
    | .null =>
      if i < 0 then Outcome.fail (.typeError "Out of bounds negative array index")
      else
        (setPath JsonCarrier.mkNull rest newVal).bind fun child =>
          Outcome.pure (JsonCarrier.mkArray (setListAt [] i.toNat child))
    | .array elems =>
      let norm : Int := if i < 0 then Int.ofNat elems.length + i else i
      if norm < 0 then Outcome.fail (.typeError "Out of bounds negative array index")
      else
        let idx := norm.toNat
        let cur := (elems[idx]?).getD JsonCarrier.mkNull
        (setPath cur rest newVal).bind fun child =>
          Outcome.pure (JsonCarrier.mkArray (setListAt elems idx child))
    | _ => Outcome.fail (.typeError s!"Cannot index {typeName v} with number")
  | [.slice s? e?], newVal =>
    match JsonCarrier.view v with
    | .string _ => Outcome.fail (.typeError "Cannot update string slices")
    | .null =>
      match JsonCarrier.view newVal with
      | .array repl => Outcome.pure (JsonCarrier.mkArray repl)
      | _ => Outcome.fail (.typeError "A slice of an array can only be assigned another array")
    | .array elems =>
      match JsonCarrier.view newVal with
      | .array repl =>
        let (lo, hi) := sliceBounds elems.length s? e?
        Outcome.pure (JsonCarrier.mkArray (spliceList elems lo hi repl))
      | _ => Outcome.fail (.typeError "A slice of an array can only be assigned another array")
    | _ => Outcome.fail (.typeError s!"Cannot slice {typeName v}")
  | .slice s? e? :: rest, newVal =>
    match JsonCarrier.view v with
    | .string _ => Outcome.fail (.typeError "Cannot update string slices")
    | .null => setPath (JsonCarrier.mkArray []) rest newVal
    | .array elems =>
      let (lo, hi) := sliceBounds elems.length s? e?
      let sub := JsonCarrier.mkArray (sliceList elems lo hi)
      (setPath sub rest newVal).bind fun updated =>
        match JsonCarrier.view updated with
        | .array repl => Outcome.pure (JsonCarrier.mkArray (spliceList elems lo hi repl))
        | _ => Outcome.fail (.typeError "A slice of an array can only be assigned another array")
    | _ => Outcome.fail (.typeError s!"Cannot slice {typeName v}")

/-- Delete one typed `JqPath` from `v`. -/
def delPath {V : Type} [JsonCarrier V] (v : V) : JqPath → Outcome V
  | [] => Outcome.pure JsonCarrier.mkNull
  | [.field k] =>
    match JsonCarrier.view v with
    | .object kvs => Outcome.pure (JsonCarrier.mkObject (removeAssoc (normalizeEntries kvs) k))
    | .null => Outcome.pure JsonCarrier.mkNull
    | _ => Outcome.fail (.typeError s!"Cannot delete string key from {typeName v}")
  | [.index i] =>
    match JsonCarrier.view v with
    | .array elems =>
      let norm : Int := if i < 0 then Int.ofNat elems.length + i else i
      if norm < 0 || norm ≥ Int.ofNat elems.length then Outcome.pure v
      else Outcome.pure (JsonCarrier.mkArray (removeListAt elems norm.toNat))
    | .null => Outcome.pure JsonCarrier.mkNull
    | _ => Outcome.fail (.typeError s!"Cannot delete number index from {typeName v}")
  | [.slice s? e?] =>
    match JsonCarrier.view v with
    | .array elems =>
      let (lo, hi) := sliceBounds elems.length s? e?
      Outcome.pure (JsonCarrier.mkArray (spliceList elems lo hi []))
    | .null => Outcome.pure JsonCarrier.mkNull
    | .string _ => Outcome.fail (.typeError "Cannot delete fields from string")
    | _ => Outcome.fail (.typeError s!"Cannot delete slice from {typeName v}")
  | .field k :: rest =>
    match JsonCarrier.view v with
    | .object kvs =>
      let norm := normalizeEntries kvs
      match lookupAssoc norm k with
      | none => Outcome.pure v
      | some cur =>
        (delPath cur rest).bind fun child =>
          Outcome.pure (JsonCarrier.mkObject (setAssoc norm k child))
    | .null => Outcome.pure JsonCarrier.mkNull
    | _ => Outcome.fail (.typeError s!"Cannot index {typeName v} with string \"{k}\"")
  | .index i :: rest =>
    match JsonCarrier.view v with
    | .array elems =>
      let norm : Int := if i < 0 then Int.ofNat elems.length + i else i
      if norm < 0 || norm ≥ Int.ofNat elems.length then Outcome.pure v
      else
        let idx := norm.toNat
        match elems[idx]? with
        | none => Outcome.pure v
        | some cur =>
          (delPath cur rest).bind fun child =>
            Outcome.pure (JsonCarrier.mkArray (setListAt elems idx child))
    | .null => Outcome.pure JsonCarrier.mkNull
    | _ => Outcome.fail (.typeError s!"Cannot index {typeName v} with number")
  | .slice s? e? :: rest =>
    match JsonCarrier.view v with
    | .array elems =>
      let (lo, hi) := sliceBounds elems.length s? e?
      let sub := JsonCarrier.mkArray (sliceList elems lo hi)
      (delPath sub rest).bind fun updated =>
        match JsonCarrier.view updated with
        | .array repl => Outcome.pure (JsonCarrier.mkArray (spliceList elems lo hi repl))
        | _ => Outcome.fail (.typeError "A slice of an array can only be assigned another array")
    | .null => Outcome.pure JsonCarrier.mkNull
    | .string _ => Outcome.fail (.typeError "Cannot delete fields from string")
    | _ => Outcome.fail (.typeError s!"Cannot delete slice from {typeName v}")

/-- Delete a list of paths in descending order so earlier array deletions do not shift later
indices (matching `jq` 1.8.1 `delpaths`). -/
def delPaths {V : Type} [JsonCarrier V] (v : V) (ps : List JqPath) : Outcome V :=
  go v (sortPathsDesc ps)
where
  go : V → List JqPath → Outcome V
    | doc, [] => Outcome.pure doc
    | doc, p :: rest => (delPath doc p).bind fun doc' => go doc' rest

/-- Apply `lhs |= rhs` over extracted paths, recording paths where `rhs` produces `empty`
for reverse-order deletion after updates. -/
def applyPipeUpdates {V : Type} [JsonCarrier V] (runRhs : V → Outcome V) :
    V → List JqPath → List JqPath → Outcome V
  | doc, [], toDelete => delPaths doc toDelete
  | doc, p :: rest, toDelete =>
    (getPath doc p).bind fun cur =>
      let rhsRes := runRhs cur
      match rhsRes.error? with
      | some e => Outcome.fail e
      | none =>
        match rhsRes.outputs with
        | [] => applyPipeUpdates runRhs doc rest (p :: toDelete)
        | newVal :: _ =>
          (setPath doc p newVal).bind fun doc' =>
            applyPipeUpdates runRhs doc' rest toDelete

/-- Apply `lhs = newVal` over all extracted paths. -/
def applySetPaths {V : Type} [JsonCarrier V] : V → List JqPath → V → Outcome V
  | doc, [], _ => Outcome.pure doc
  | doc, p :: rest, newVal =>
    (setPath doc p newVal).bind fun doc' => applySetPaths doc' rest newVal

/-- Apply `lhs op= rhsVal` (`+=`, `-=`, `*=`) over all extracted paths. -/
def applyBinUpdatePaths {V : Type} [JsonCarrier V] (op : BinOp) :
    V → List JqPath → V → Outcome V
  | doc, [], _ => Outcome.pure doc
  | doc, p :: rest, rv =>
    (getPath doc p).bind fun cur =>
      (evalBinOpVal op cur rv).bind fun updated =>
        (setPath doc p updated).bind fun doc' =>
          applyBinUpdatePaths op doc' rest rv

/-- Apply `lhs //= rhsVal` over all extracted paths. -/
def applyDefinedOrPaths {V : Type} [JsonCarrier V] : V → List JqPath → V → Outcome V
  | doc, [], _ => Outcome.pure doc
  | doc, p :: rest, rv =>
    (getPath doc p).bind fun cur =>
      if isFalsy cur then
        (setPath doc p rv).bind fun doc' => applyDefinedOrPaths doc' rest rv
      else
        applyDefinedOrPaths doc rest rv

/-- Helper to enumerate `(path, val)` pairs for array elements `0, 1, ...`. -/
def iterArrayPaths {V : Type} (base : JqPath) : Nat → List V → List (JqPath × V)
  | _, [] => []
  | i, x :: xs => (base ++ [.index (Int.ofNat i)], x) :: iterArrayPaths base (i + 1) xs

mutual
  /-- Pre-order DFS collecting `(JqPath, value)` pairs for `..` / `recurse` up to `depth`. -/
  def recursePathsFuel {V : Type} [JsonCarrier V] : Nat → JqPath → V → List (JqPath × V)
    | 0, base, v => [(base, v)]
    | depth + 1, base, v =>
      (base, v) ::
        match JsonCarrier.view v with
        | .array elems => recurseArrayPathsFuel depth base 0 elems
        | .object kvs => recurseObjPathsFuel depth base (normalizeEntries kvs)
        | _ => []

  def recurseArrayPathsFuel {V : Type} [JsonCarrier V] :
      Nat → JqPath → Nat → List V → List (JqPath × V)
    | _, _, _, [] => []
    | depth, base, i, x :: xs =>
      recursePathsFuel depth (base ++ [.index (Int.ofNat i)]) x ++
        recurseArrayPathsFuel depth base (i + 1) xs

  def recurseObjPathsFuel {V : Type} [JsonCarrier V] :
      Nat → JqPath → List (String × V) → List (JqPath × V)
    | _, _, [] => []
    | depth, base, (k, val) :: rest =>
      recursePathsFuel depth (base ++ [.field k]) val ++
        recurseObjPathsFuel depth base rest
end

/-- Collect all `(JqPath, value)` pairs in pre-order DFS up to `defaultValueDepth` (256). -/
def recursePaths {V : Type} [JsonCarrier V] (v : V) : List (JqPath × V) :=
  recursePathsFuel defaultValueDepth [] v

/-- Collect all values in pre-order DFS up to `defaultValueDepth` (256) (`..` / `recurse`). -/
def recurseValues {V : Type} [JsonCarrier V] (v : V) : List V :=
  (recursePaths v).map Prod.snd

/-- Bounded pre-order recursion loop for `recurse(f)` (bounded by `fuel`). -/
def runRecurse1 {V : Type} (step : V → Outcome V) : Nat → V → Outcome V
  | 0, _ => Outcome.fail (.callDepthExceeded "recurse" 1)
  | fuel + 1, v => (Outcome.pure v).append ((step v).bind (runRecurse1 step fuel))

/-- Bounded pre-order recursion loop for `recurse(f; cond)` (bounded by `fuel`). -/
def runRecurse2 {V : Type} [JsonCarrier V]
    (step : V → Outcome V) (checkCond : V → Outcome V) : Nat → V → Outcome V
  | 0, _ => Outcome.fail (.callDepthExceeded "recurse" 2)
  | fuel + 1, v =>
    let filtered := (step v).bind fun u =>
      (checkCond u).bind fun b =>
        if isFalsy b then Outcome.empty else Outcome.pure u
    (Outcome.pure v).append (filtered.bind (runRecurse2 step checkCond fuel))

/-- Default call-depth fuel for user-defined `def` filter invocations.
Explicitly bounded (NOT unbounded recursion); exceeding this limit returns
`EvalError.callDepthExceeded`. -/
def defaultCallFuel : Nat := 64

mutual
  /-- Evaluate a `jq` `Expr` on one JSON value `v` under environment `env`, delegating
  user-defined `def` filter invocations to `invokeFn`. Structurally recursive on `Expr`. -/
  def evalWithCall {V : Type} [JsonCarrier V]
      (invokeFn : String → Nat → Env V → Expr → V → Outcome V)
      (env : Env V) : Expr → V → Outcome V
    | .identity, v => Outcome.pure v
    | .lit l, _ => Outcome.pure (evalLiteral l)
    | .empty, _ => Outcome.empty
    | .var name, _ =>
      match env.lookup? name with
      | some val => Outcome.pure val
      | none => Outcome.fail (.unboundVar name)
    | .bind valExpr pats body, v =>
      (evalWithCall invokeFn env valExpr v).bind fun u =>
        match pats with
        | [.var name] => evalWithCall invokeFn (env.bind name u) body v
        | ps =>
          let nullDefaults := (boundVarsList ps).map fun n => (n, JsonCarrier.mkNull)
          (evalAltPatternsWith invokeFn env v ps u).bind fun bs =>
            evalWithCall invokeFn ((env.extend nullDefaults).extend bs) body v
    | .reduce source [.var name] init update, v =>
      (evalWithCall invokeFn env init v).bind fun acc0 =>
        let srcRes := evalWithCall invokeFn env source v
        match srcRes.error? with
        | some e => Outcome.fail e
        | none =>
          runReduceLoop (fun u => Outcome.pure (env.bind name u))
            (fun env' acc => evalWithCall invokeFn env' update acc) srcRes.outputs acc0
    | .reduce source pats init update, v =>
      (evalWithCall invokeFn env init v).bind fun acc0 =>
        let srcRes := evalWithCall invokeFn env source v
        match srcRes.error? with
        | some e => Outcome.fail e
        | none =>
          let nullDefaults := (boundVarsList pats).map fun n => (n, JsonCarrier.mkNull)
          let matchPat := fun u =>
            (evalAltPatternsWith invokeFn env v pats u).bind fun bs =>
              Outcome.pure ((env.extend nullDefaults).extend bs)
          runReduceLoop matchPat (fun env' acc => evalWithCall invokeFn env' update acc)
            srcRes.outputs acc0
    | .foreach source [.var name] init update none, v =>
      (evalWithCall invokeFn env init v).bind fun acc0 =>
        let srcRes := evalWithCall invokeFn env source v
        match srcRes.error? with
        | some e => Outcome.fail e
        | none =>
          runForeachLoop (fun u => Outcome.pure (env.bind name u))
            (fun env' acc => evalWithCall invokeFn env' update acc)
            (fun _ acc' => Outcome.pure acc') srcRes.outputs acc0
    | .foreach source pats init update none, v =>
      (evalWithCall invokeFn env init v).bind fun acc0 =>
        let srcRes := evalWithCall invokeFn env source v
        match srcRes.error? with
        | some e => Outcome.fail e
        | none =>
          let nullDefaults := (boundVarsList pats).map fun n => (n, JsonCarrier.mkNull)
          let matchPat := fun u =>
            (evalAltPatternsWith invokeFn env v pats u).bind fun bs =>
              Outcome.pure ((env.extend nullDefaults).extend bs)
          runForeachLoop matchPat (fun env' acc => evalWithCall invokeFn env' update acc)
            (fun _ acc' => Outcome.pure acc') srcRes.outputs acc0
    | .foreach source [.var name] init update (some extract), v =>
      (evalWithCall invokeFn env init v).bind fun acc0 =>
        let srcRes := evalWithCall invokeFn env source v
        match srcRes.error? with
        | some e => Outcome.fail e
        | none =>
          runForeachLoop (fun u => Outcome.pure (env.bind name u))
            (fun env' acc => evalWithCall invokeFn env' update acc)
            (fun env' acc' => evalWithCall invokeFn env' extract acc') srcRes.outputs acc0
    | .foreach source pats init update (some extract), v =>
      (evalWithCall invokeFn env init v).bind fun acc0 =>
        let srcRes := evalWithCall invokeFn env source v
        match srcRes.error? with
        | some e => Outcome.fail e
        | none =>
          let nullDefaults := (boundVarsList pats).map fun n => (n, JsonCarrier.mkNull)
          let matchPat := fun u =>
            (evalAltPatternsWith invokeFn env v pats u).bind fun bs =>
              Outcome.pure ((env.extend nullDefaults).extend bs)
          runForeachLoop matchPat (fun env' acc => evalWithCall invokeFn env' update acc)
            (fun env' acc' => evalWithCall invokeFn env' extract acc') srcRes.outputs acc0
    | .defFunc name params body rest, v =>
      evalWithCall invokeFn (env.bindFunc name params body) rest v
    | .breakLabel name, _ =>
      Outcome.fail (.breakLabel name)
    | .label name body, v =>
      let res := evalWithCall invokeFn env body v
      match res.error? with
      | some (.breakLabel bname) =>
        if bname == name then Outcome.ok res.outputs else res
      | _ => res
    | .update op lhs rhs, v =>
      let pathRes := evalPathsWith invokeFn env lhs v
      match pathRes.error? with
      | some e => Outcome.fail e
      | none =>
        let paths := pathRes.outputs.map Prod.fst
        match op with
        | .pipe =>
          applyPipeUpdates (fun cur => evalWithCall invokeFn env rhs cur) v paths []
        | .set =>
          (evalWithCall invokeFn env rhs v).bind fun newVal =>
            applySetPaths v paths newVal
        | .add =>
          (evalWithCall invokeFn env rhs v).bind fun rv =>
            applyBinUpdatePaths .add v paths rv
        | .sub =>
          (evalWithCall invokeFn env rhs v).bind fun rv =>
            applyBinUpdatePaths .sub v paths rv
        | .mul =>
          (evalWithCall invokeFn env rhs v).bind fun rv =>
            applyBinUpdatePaths .mul v paths rv
        | .div =>
          (evalWithCall invokeFn env rhs v).bind fun rv =>
            applyBinUpdatePaths .div v paths rv
        | .mod =>
          (evalWithCall invokeFn env rhs v).bind fun rv =>
            applyBinUpdatePaths .mod v paths rv
        | .definedOr =>
          (evalWithCall invokeFn env rhs v).bind fun rv =>
            applyDefinedOrPaths v paths rv
    | .pipe lhs rhs, v =>
      (evalWithCall invokeFn env lhs v).bind (evalWithCall invokeFn env rhs)
    | .comma lhs rhs, v =>
      (evalWithCall invokeFn env lhs v).append (evalWithCall invokeFn env rhs v)
    | .field target name opt, v =>
      (evalWithCall invokeFn env target v).bind fun t => indexField t name opt
    | .index target idx opt, v =>
      (evalWithCall invokeFn env target v).bind fun t =>
        (evalWithCall invokeFn env idx v).bind fun i => indexByValue t i opt
    | .slice target start? stop? opt, v =>
      (evalWithCall invokeFn env target v).bind fun t =>
        match start?, stop? with
        | none, none => evalSliceVals t none none opt
        | some s, none =>
          (evalWithCall invokeFn env s v).bind fun sv => evalSliceVals t (some sv) none opt
        | none, some e =>
          (evalWithCall invokeFn env e v).bind fun ev => evalSliceVals t none (some ev) opt
        | some s, some e =>
          (evalWithCall invokeFn env s v).bind fun sv =>
            (evalWithCall invokeFn env e v).bind fun ev => evalSliceVals t (some sv) (some ev) opt
    | .iter target opt, v =>
      (evalWithCall invokeFn env target v).bind fun t => evalIterVal t opt
    | .optional inner, v =>
      (evalWithCall invokeFn env inner v).suppressError
    | .tryCatch body handler?, v =>
      let res := evalWithCall invokeFn env body v
      match res.error? with
      | none => res
      | some err =>
        match handler? with
        | none => Outcome.ok res.outputs
        | some h =>
          let errVal := JsonCarrier.mkString err.render
          (Outcome.ok res.outputs).append (evalWithCall invokeFn env h errVal)
    | .array none, _ =>
      Outcome.pure (JsonCarrier.mkArray [])
    | .array (some elem), v =>
      let res := evalWithCall invokeFn env elem v
      match res.error? with
      | some e => Outcome.fail e
      | none => Outcome.pure (JsonCarrier.mkArray res.outputs)
    | .object entries, v =>
      evalObjEntriesWith invokeFn env entries v [[]]
    | .cond pred thenB elseB, v =>
      (evalWithCall invokeFn env pred v).bind fun b =>
        if isFalsy b then evalWithCall invokeFn env elseB v else evalWithCall invokeFn env thenB v
    | .definedOr lhs rhs, v =>
      let res := evalWithCall invokeFn env lhs v
      let truthy := res.outputs.filter fun x => !isFalsy x
      match res.error? with
      | some e => { outputs := truthy, error? := some e }
      | none =>
        if truthy.isEmpty then evalWithCall invokeFn env rhs v
        else Outcome.ok truthy
    | .binOp .and lhs rhs, v =>
      (evalWithCall invokeFn env lhs v).bind fun a =>
        if isFalsy a then Outcome.pure (JsonCarrier.mkBool false)
        else (evalWithCall invokeFn env rhs v).bind fun b =>
          Outcome.pure (JsonCarrier.mkBool (!isFalsy b))
    | .binOp .or lhs rhs, v =>
      (evalWithCall invokeFn env lhs v).bind fun a =>
        if !isFalsy a then Outcome.pure (JsonCarrier.mkBool true)
        else (evalWithCall invokeFn env rhs v).bind fun b =>
          Outcome.pure (JsonCarrier.mkBool (!isFalsy b))
    | .binOp op lhs rhs, v =>
      (evalWithCall invokeFn env lhs v).bind fun a =>
        (evalWithCall invokeFn env rhs v).bind fun b => evalBinOpVal op a b
    | .neg inner, v =>
      (evalWithCall invokeFn env inner v).bind fun x =>
        match JsonCarrier.view x with
        | .number n => Outcome.pure (JsonCarrier.mkNumber (Num.neg n))
        | _ => Outcome.fail (.typeError s!"{typeName x} cannot be negated")
    | .select pred, v =>
      (evalWithCall invokeFn env pred v).bind fun b =>
        if isFalsy b then Outcome.empty else Outcome.pure v
    | .builtin name [], v =>
      match env.lookupFunc? name 0 with
      | some (.mk fnName [] body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName [] body capVars capFuncs
        invokeFn name 0 { bindings := capVars, funcs := selfClosure :: capFuncs } body v
      | _ =>
        if name == "recurse" then Outcome.ok (recurseValues v)
        else evalNullaryBuiltin name v
    | .builtin name [arg], v =>
      match env.lookupFunc? name 1 with
      | some (.mk fnName [.val vname] body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName [.val vname] body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        (evalWithCall invokeFn env arg v).bind fun u =>
          invokeFn name 1 (calleeBase.bind vname u) body v
      | some (.mk fnName [.filter pname] body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName [.filter pname] body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        invokeFn name 1 (calleeBase.bindFilterParam pname arg env) body v
      | some _ => Outcome.fail (.typeError "function arity mismatch")
      | none =>
        match name with
        | "has" =>
          (evalWithCall invokeFn env arg v).bind fun k =>
            match JsonCarrier.view v, JsonCarrier.view k with
            | .object kvs, .string s => Outcome.pure (JsonCarrier.mkBool (hasAssoc kvs s))
            | .array xs, .number n =>
              let idx := Num.truncInt n
              let ok := idx ≥ 0 && idx < Int.ofNat xs.length
              Outcome.pure (JsonCarrier.mkBool ok)
            | _, _ =>
              Outcome.fail (.typeError s!"Cannot check whether {typeName v} has a {typeName k} key")
        | "map" =>
          let elems := evalIterVal v false
          match elems.error? with
          | some e => Outcome.fail e
          | none =>
            let mapped := Outcome.flatMapList (evalWithCall invokeFn env arg) elems.outputs
            match mapped.error? with
            | some e => Outcome.fail e
            | none => Outcome.pure (JsonCarrier.mkArray mapped.outputs)
        | "first" =>
          let res := evalWithCall invokeFn env arg v
          match res.outputs with
          | x :: _ => Outcome.pure x
          | [] =>
            match res.error? with
            | some e => Outcome.fail e
            | none => Outcome.empty
        | "last" =>
          let res := evalWithCall invokeFn env arg v
          match res.error? with
          | some e => Outcome.fail e
          | none =>
            match res.outputs.getLast? with
            | some x => Outcome.pure x
            | none => Outcome.empty
        | "error" =>
          (evalWithCall invokeFn env arg v).bind fun msgVal =>
            match JsonCarrier.view msgVal with
            | .string s => Outcome.fail (.userError s)
            | _ => Outcome.fail (.userError (typeName msgVal))
        | "path" =>
          let res := evalPathsWith invokeFn env arg v
          match res.error? with
          | some e => { outputs := res.outputs.map (fun (p, _) => jqPathToJson p), error? := some e }
          | none => Outcome.ok (res.outputs.map (fun (p, _) => jqPathToJson p))
        | "del" =>
          let res := evalPathsWith invokeFn env arg v
          match res.error? with
          | some e => Outcome.fail e
          | none => delPaths v (res.outputs.map Prod.fst)
        | "getpath" =>
          (evalWithCall invokeFn env arg v).bind fun pVal =>
            match jqPathOfJson? pVal with
            | some p => getPath v p
            | none => Outcome.fail (.typeError "Path must be specified as an array")
        | "delpaths" =>
          (evalWithCall invokeFn env arg v).bind fun psVal =>
            match JsonCarrier.view psVal with
            | .array items =>
              match items.mapM jqPathOfJson? with
              | some ps => delPaths v ps
              | none => Outcome.fail (.typeError "Paths must be specified as an array of arrays")
            | _ => Outcome.fail (.typeError "Paths must be specified as an array")
        | "recurse" =>
          runRecurse1 (evalWithCall invokeFn env arg) defaultCallFuel v
        | _ => Outcome.fail (.unknownBuiltin name 1)
    | .builtin "setpath" [pExpr, vExpr], v =>
      match env.lookupFunc? "setpath" 2 with
      | some (.mk fnName params body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName params body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        (bindFuncArgsWith invokeFn env params [pExpr, vExpr] calleeBase v).bind fun calleeEnv =>
          invokeFn "setpath" 2 calleeEnv body v
      | none =>
        (evalWithCall invokeFn env pExpr v).bind fun pVal =>
          match jqPathOfJson? pVal with
          | none => Outcome.fail (.typeError "Path must be specified as an array")
          | some p =>
            (evalWithCall invokeFn env vExpr v).bind fun newVal =>
              setPath v p newVal
    | .builtin "recurse" [fExpr, condExpr], v =>
      match env.lookupFunc? "recurse" 2 with
      | some (.mk fnName params body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName params body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        (bindFuncArgsWith invokeFn env params [fExpr, condExpr] calleeBase v).bind fun calleeEnv =>
          invokeFn "recurse" 2 calleeEnv body v
      | none =>
        runRecurse2 (evalWithCall invokeFn env fExpr) (evalWithCall invokeFn env condExpr)
          defaultCallFuel v
    | .builtin name args, v =>
      match env.lookupFunc? name args.length with
      | some (.mk fnName params body capVars capFuncs) =>
        let selfClosure := FuncClosure.mk fnName params body capVars capFuncs
        let calleeBase : Env V := { bindings := capVars, funcs := selfClosure :: capFuncs }
        (bindFuncArgsWith invokeFn env params args calleeBase v).bind fun calleeEnv =>
          invokeFn name args.length calleeEnv body v
      | none => Outcome.fail (.unknownBuiltin name args.length)

  /-- Bind formal parameters (`Param.filter` call-by-name, `Param.val` call-by-value)
  for a user-defined function invocation. -/
  def bindFuncArgsWith {V : Type} [JsonCarrier V]
      (invokeFn : String → Nat → Env V → Expr → V → Outcome V) (callerEnv : Env V) :
      List Param → List Expr → Env V → V → Outcome (Env V)
    | [], [], calleeEnv, _ => Outcome.pure calleeEnv
    | .filter pname :: ps, argExpr :: rest, calleeEnv, v =>
      bindFuncArgsWith invokeFn callerEnv ps rest
        (calleeEnv.bindFilterParam pname argExpr callerEnv) v
    | .val vname :: ps, argExpr :: rest, calleeEnv, v =>
      (evalWithCall invokeFn callerEnv argExpr v).bind fun u =>
        bindFuncArgsWith invokeFn callerEnv ps rest (calleeEnv.bind vname u) v
    | _, _, _, _ => Outcome.fail (.typeError "function arity mismatch")

  /-- Evaluate object constructor entries left-to-right, producing the Cartesian product
  of objects (rightmost entry varies fastest, matching `jq` 1.8.1). -/
  def evalObjEntriesWith {V : Type} [JsonCarrier V]
      (invokeFn : String → Nat → Env V → Expr → V → Outcome V) (env : Env V) :
      List (ObjEntry Expr) → V → List (List (String × V)) → Outcome V
    | [], _, partials =>
      Outcome.ok (partials.map fun kvs => JsonCarrier.mkObject kvs)
    | ⟨k, valExpr⟩ :: rest, v, partials =>
      let keyRes : Outcome String :=
        match k with
        | .lit name => Outcome.pure name
        | .expr kExpr =>
          let kr := evalWithCall invokeFn env kExpr v
          let mapped := Outcome.flatMapList (fun kv =>
            match JsonCarrier.view kv with
            | .string s => Outcome.pure s
            | _ => Outcome.fail (.typeError s!"Cannot use {typeName kv} as object key")) kr.outputs
          match mapped.error? with
          | some e => { outputs := mapped.outputs, error? := some e }
          | none => { outputs := mapped.outputs, error? := kr.error? }
      let valRes := evalWithCall invokeFn env valExpr v
      match keyRes.error? with
      | some e => Outcome.fail e
      | none =>
        match valRes.error? with
        | some e => Outcome.fail e
        | none =>
          let nextPartials :=
            partials.flatMap fun p =>
              keyRes.outputs.flatMap fun kn =>
                valRes.outputs.map fun vv =>
                  setAssoc p kn vv
          evalObjEntriesWith invokeFn env rest v nextPartials

  /-- Evaluate `?//`-separated alternative destructuring patterns, returning the bindings
  of the first succeeding branch (or the last branch's error if all fail). -/
  def evalAltPatternsWith {V : Type} [JsonCarrier V]
      (invokeFn : String → Nat → Env V → Expr → V → Outcome V)
      (env : Env V) (origInput : V) :
      List (Pattern Expr) → V → Outcome (List (String × V))
    | [], _ => Outcome.fail (.typeError "empty destructuring pattern")
    | [p], u => evalPatternWith invokeFn env origInput p u
    | p :: rest, u =>
      let res := evalPatternWith invokeFn env origInput p u
      match res.error? with
      | none => res
      | some _ => evalAltPatternsWith invokeFn env origInput rest u

  /-- Match one destructuring pattern against value `u`, returning the produced variable
  bindings (newest-first for lexical shadowing). -/
  def evalPatternWith {V : Type} [JsonCarrier V]
      (invokeFn : String → Nat → Env V → Expr → V → Outcome V)
      (env : Env V) (origInput : V) :
      Pattern Expr → V → Outcome (List (String × V))
    | .var name, u => Outcome.pure [(name, u)]
    | .array ps, u =>
      match JsonCarrier.view u with
      | .array elems => evalArrayPatsWith invokeFn env origInput ps elems 0
      | .null => evalArrayPatsWith invokeFn env origInput ps [] 0
      | _ => Outcome.fail (.typeError s!"Cannot index {typeName u} with number")
    | .object entries, u =>
      match JsonCarrier.view u with
      | .object _ | .null => evalObjPatsWith invokeFn env origInput entries u
      | _ => Outcome.fail (.typeError s!"Cannot index {typeName u} with string")

  def evalArrayPatsWith {V : Type} [JsonCarrier V]
      (invokeFn : String → Nat → Env V → Expr → V → Outcome V)
      (env : Env V) (origInput : V) :
      List (Pattern Expr) → List V → Nat → Outcome (List (String × V))
    | [], _, _ => Outcome.pure []
    | p :: rest, elems, idx =>
      let elem := match elems[idx]? with | some x => x | none => JsonCarrier.mkNull
      (evalPatternWith invokeFn env origInput p elem).bind fun bs1 =>
        (evalArrayPatsWith invokeFn env origInput rest elems (idx + 1)).bind fun bs2 =>
          Outcome.pure (bs2 ++ bs1)

  def evalObjPatsWith {V : Type} [JsonCarrier V]
      (invokeFn : String → Nat → Env V → Expr → V → Outcome V)
      (env : Env V) (origInput : V) :
      List (PatObjEntry Expr (Pattern Expr)) → V → Outcome (List (String × V))
    | [], _ => Outcome.pure []
    | .bindVar name none :: rest, u =>
      (indexField u name false).bind fun fv =>
        (evalObjPatsWith invokeFn env origInput rest u).bind fun bs2 =>
          Outcome.pure (bs2 ++ [(name, fv)])
    | .bindVar name (some p) :: rest, u =>
      (indexField u name false).bind fun fv =>
        (evalPatternWith invokeFn env origInput p fv).bind fun bs1 =>
          (evalObjPatsWith invokeFn env origInput rest u).bind fun bs2 =>
            Outcome.pure (bs2 ++ bs1 ++ [(name, fv)])
    | .field (.lit name) p :: rest, u =>
      (indexField u name false).bind fun fv =>
        (evalPatternWith invokeFn env origInput p fv).bind fun bs1 =>
          (evalObjPatsWith invokeFn env origInput rest u).bind fun bs2 =>
            Outcome.pure (bs2 ++ bs1)
    | .field (.expr kExpr) p :: rest, u =>
      (evalWithCall invokeFn env kExpr origInput).bind fun kv =>
        match JsonCarrier.view kv with
        | .string kName =>
          (indexField u kName false).bind fun fv =>
            (evalPatternWith invokeFn env origInput p fv).bind fun bs1 =>
              (evalObjPatsWith invokeFn env origInput rest u).bind fun bs2 =>
                Outcome.pure (bs2 ++ bs1)
        | _ => Outcome.fail (.typeError s!"Cannot index {typeName u} with {typeName kv}")

  /-- Track `(JqPath, currentValue)` pairs selected by a path expression `e` on `v`. -/
  def evalPathsWith {V : Type} [JsonCarrier V]
      (invokeFn : String → Nat → Env V → Expr → V → Outcome V)
      (env : Env V) : Expr → V → Outcome (JqPath × V)
    | .identity, v => Outcome.pure ([], v)
    | .empty, _ => Outcome.empty
    | .pipe lhs rhs, v =>
      (evalPathsWith invokeFn env lhs v).bind fun (p1, v1) =>
        (evalPathsWith invokeFn env rhs v1).bind fun (p2, v2) =>
          Outcome.pure (p1 ++ p2, v2)
    | .comma lhs rhs, v =>
      (evalPathsWith invokeFn env lhs v).append (evalPathsWith invokeFn env rhs v)
    | .field target name opt, v =>
      (evalPathsWith invokeFn env target v).bind fun (p, t) =>
        (indexField t name opt).bind fun child =>
          Outcome.pure (p ++ [.field name], child)
    | .index target idx opt, v =>
      (evalPathsWith invokeFn env target v).bind fun (p, t) =>
        (evalWithCall invokeFn env idx v).bind fun iVal =>
          match JsonCarrier.view iVal with
          | .string k =>
            (indexField t k opt).bind fun child =>
              Outcome.pure (p ++ [.field k], child)
          | .number n =>
            let i := Num.truncInt n
            (indexByValue t iVal opt).bind fun child =>
              Outcome.pure (p ++ [.index i], child)
          | _ =>
            if opt then Outcome.empty
            else Outcome.fail (.typeError s!"Cannot index {typeName t} with {typeName iVal}")
    | .slice target start? stop? opt, v =>
      let stepSlice (p : JqPath) (t : V) (sv? ev? : Option V) : Outcome (JqPath × V) :=
        let sNum? := match sv? with
          | none => some none
          | some sv => match JsonCarrier.view sv with
            | .null => some none
            | .number n => some (some n)
            | _ => none
        let eNum? := match ev? with
          | none => some none
          | some ev => match JsonCarrier.view ev with
            | .null => some none
            | .number n => some (some n)
            | _ => none
        match sNum?, eNum? with
        | some sn?, some en? =>
          (evalSliceVals t sv? ev? opt).bind fun sliced =>
            Outcome.pure (p ++ [.slice sn? en?], sliced)
        | _, _ =>
          if opt then Outcome.empty
          else Outcome.fail (.typeError "Start and end indices of a slice must be numbers")
      (evalPathsWith invokeFn env target v).bind fun (p, t) =>
        match start?, stop? with
        | none, none => stepSlice p t none none
        | some s, none =>
          (evalWithCall invokeFn env s v).bind fun sv => stepSlice p t (some sv) none
        | none, some e =>
          (evalWithCall invokeFn env e v).bind fun ev => stepSlice p t none (some ev)
        | some s, some e =>
          (evalWithCall invokeFn env s v).bind fun sv =>
            (evalWithCall invokeFn env e v).bind fun ev => stepSlice p t (some sv) (some ev)
    | .iter target opt, v =>
      (evalPathsWith invokeFn env target v).bind fun (p, t) =>
        match JsonCarrier.view t with
        | .array elems => Outcome.ok (iterArrayPaths p 0 elems)
        | .object kvs =>
          Outcome.ok ((normalizeEntries kvs).map fun (k, val) => (p ++ [.field k], val))
        | _ =>
          if opt then Outcome.empty
          else Outcome.fail (.typeError s!"Cannot iterate over {typeName t}")
    | .optional inner, v =>
      (evalPathsWith invokeFn env inner v).suppressError
    | .select pred, v =>
      (evalWithCall invokeFn env pred v).bind fun b =>
        if isFalsy b then Outcome.empty else Outcome.pure ([], v)
    | .cond pred thenB elseB, v =>
      (evalWithCall invokeFn env pred v).bind fun b =>
        if isFalsy b then evalPathsWith invokeFn env elseB v
        else evalPathsWith invokeFn env thenB v
    | .bind valExpr [.var name] body, v =>
      (evalWithCall invokeFn env valExpr v).bind fun u =>
        evalPathsWith invokeFn (env.bind name u) body v
    | .bind valExpr pats body, v =>
      (evalWithCall invokeFn env valExpr v).bind fun u =>
        let nullDefaults := (boundVarsList pats).map fun n => (n, JsonCarrier.mkNull)
        (evalAltPatternsWith invokeFn env v pats u).bind fun bs =>
          evalPathsWith invokeFn ((env.extend nullDefaults).extend bs) body v
    | .defFunc name params body rest, v =>
      evalPathsWith invokeFn (env.bindFunc name params body) rest v
    | .builtin "recurse" [], v =>
      Outcome.ok (recursePaths v)
    | _, _ =>
      Outcome.fail (.typeError "Invalid path expression")
end

/-- Evaluate a `jq` `Expr` with explicit bounded call-depth `fuel` for user-defined `def`
invocations (structurally recursive on `fuel`). -/
def evalFuel {V : Type} [JsonCarrier V] : Nat → Env V → Expr → V → Outcome V
  | 0, env, e, v =>
    evalWithCall (fun name arity _ _ _ => Outcome.fail (.callDepthExceeded name arity)) env e v
  | fuel + 1, env, e, v =>
    evalWithCall (fun _ _ calleeEnv body val => evalFuel fuel calleeEnv body val) env e v

/-- Bind formal parameters under explicit call-depth `fuel`. -/
def bindFuncArgsFuel {V : Type} [JsonCarrier V] :
    Nat → Env V → List Param → List Expr → Env V → V → Outcome (Env V)
  | 0, callerEnv, params, args, calleeEnv, v =>
    bindFuncArgsWith (fun name arity _ _ _ => Outcome.fail (.callDepthExceeded name arity))
      callerEnv params args calleeEnv v
  | fuel + 1, callerEnv, params, args, calleeEnv, v =>
    bindFuncArgsWith (fun _ _ cEnv body val => evalFuel fuel cEnv body val)
      callerEnv params args calleeEnv v

/-- Evaluate a `jq` `Expr` on one JSON value `v` under environment `env` using `defaultCallFuel`. -/
def eval {V : Type} [JsonCarrier V] (env : Env V) (e : Expr) (v : V) : Outcome V :=
  evalFuel defaultCallFuel env e v

/-- Evaluate object constructor entries using `defaultCallFuel`. -/
def evalObjEntries {V : Type} [JsonCarrier V] (env : Env V)
    (entries : List (ObjEntry Expr)) (v : V) (partials : List (List (String × V))) : Outcome V :=
  evalObjEntriesWith (fun _ _ cEnv body val => evalFuel (defaultCallFuel - 1) cEnv body val)
    env entries v partials

/-! ## Small compilation & execution API (CLI-bridge friendly) -/

/-- Compiled `jq` filter (carrier-independent AST + source text). -/
structure Compiled where
  source : String
  expr : Expr
deriving BEq, Repr, Inhabited

/-- Compile a `jq` 1.8.1 filter source string. -/
def compile (src : String) : Except ParseError Compiled := do
  let expr ← parse src
  .ok { source := src, expr := expr }

/-- Execute a compiled filter on one JSON value under an optional variable environment. -/
def runCompiled {V : Type} [JsonCarrier V] (c : Compiled) (input : V)
    (env : Env V := Env.empty) : Outcome V :=
  eval env c.expr input

/-- Parse and execute a `jq` filter source string on one JSON value. -/
def run {V : Type} [JsonCarrier V] (src : String) (input : V)
    (env : Env V := Env.empty) : Except ParseError (Outcome V) := do
  let c ← compile src
  .ok (runCompiled c input env)

end Silmaril.Formats.Jq
