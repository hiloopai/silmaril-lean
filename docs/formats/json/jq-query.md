# The `jq` 1.8.1 Query Language (Core Slice)

`Silmaril.Formats.Jq` formalizes a total, carrier-generic core slice of the `jq` 1.8.1 query
language (pinned to upstream `jqlang/jq` tag `jq-1.8.1`, `src/parser.y` and `src/lexer.l`).
Because evaluation is parameterized by the `JsonCarrier` typeclass, the same parser, AST,
evaluator, and algebraic laws work over both `Lean.Json` and `Silmaril.Formats.Json.Tree.Rfc`.

All runnable snippets below are verified in
[`Silmaril.Formats.Jq.DocExamples`](../../../Silmaril/Formats/Jq/DocExamples.lean); broader
test suites live in
[`Silmaril.Formats.Jq.Examples`](../../../Silmaril/Formats/Jq/Examples.lean) and
[`Silmaril.Formats.Jq.SyntaxExamples`](../../../Silmaril/Formats/Jq/SyntaxExamples.lean).

```sh
lake build --wfail +Silmaril.Formats.Jq.DocExamples +Silmaril.Formats.Jq.Examples \
  +Silmaril.Formats.Jq.SyntaxExamples +Silmaril.Formats.Jq.Thms +Silmaril.Formats.Jq.Tactic
```

*(To run `Silmaril.Formats.Jq` filters end-to-end through the `jq` 1.8.1 CLI and `Lean.Json`
codec, see [`Silmaril.Apps.Jq` in `jq-cli.md`](jq-cli.md#5-end-to-end-concrete-bridge-silmarilappsjq).)*

---

## 1. The `parse` / `compile` / `eval` / `run` pipeline

| Entry point | Type | Purpose |
| --- | --- | --- |
| `parse` | `String → Except ParseError Expr` | Lex and parse a `jq` 1.8.1 filter string into the carrier-independent AST |
| `compile` | `String → Except ParseError Compiled` | Parse and bundle `{ source, expr }` for reuse across inputs |
| `eval` | `[JsonCarrier V] → Env V → Expr → V → Outcome V` | Evaluate an `Expr` directly on one JSON value under variable environment `Env V` |
| `runCompiled` | `[JsonCarrier V] → Compiled → V → Env V := Env.empty → Outcome V` | Evaluate a `Compiled` filter on one JSON value |
| `run` | `[JsonCarrier V] → String → V → Env V := Env.empty → Except ParseError (Outcome V)` | Parse, compile, and evaluate in one step |

```lean
import Silmaril.Formats.Jq.Thms

open Silmaril.Formats.Jq

private def jNum (n : Int) : Lean.Json := Lean.Json.num (Lean.JsonNumber.fromInt n)
private def jArr (xs : List Lean.Json) : Lean.Json := Lean.Json.arr xs.toArray
private def jObj (kvs : List (String × Lean.Json)) : Lean.Json := Lean.Json.mkObj kvs

private def sample : Lean.Json :=
  jObj [("items", jArr [jNum 1, jNum 2, jNum 3, jNum 4])]

-- Compile once, run on an input value:
#guard match compile ".items[] | select(. > 2)" with
  | .ok prog => runCompiled prog sample == Outcome.ok [jNum 3, jNum 4]
  | .error _ => false

-- One-shot parse + evaluate:
#guard match run ".items | map(. * 10)" sample with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 20, jNum 30, jNum 40]]
  | .error _ => false

-- External `$var` bindings via `Env`:
#guard match run "\"hi \" + $who" (.null : Lean.Json) { bindings := [("who", .str "silmaril")] } with
  | .ok out => out == Outcome.ok [.str "hi silmaril"]
  | .error _ => false
```

---

## 2. Ordered results and runtime errors (`Outcome`, `EvalError`)

Evaluating a filter produces an `Outcome V`:

```lean
structure Outcome (V : Type) where
  outputs : List V := []
  error? : Option EvalError := none
```

- **Ordered multi-value streams**: `outputs` preserves exact `jq` emission order (comma `,`,
  pipe `|`, array/object iterators `.[]`, and object Cartesian products where the rightmost key
  varies fastest).
- **Error short-circuiting with prefix preservation**: if a runtime error (`EvalError.typeError`,
  `unboundVar`, `unknownBuiltin`, `userError`, `callDepthExceeded`, `breakLabel`, `inputEof`,
  `inputParseError`) occurs after earlier outputs were emitted, evaluation stops at the error while
  keeping all prior outputs in `outputs` — matching `jq`'s streaming semantics and
  `Silmaril.Cli.Jq.FilterOutcome`.
- **Error handling**: postfix `?` (`Outcome.suppressError`) clears `error?` while keeping prior
  outputs; `try body catch handler` passes the error message string to `handler` after prior
  outputs.

```lean
-- `1` is preserved before `error("boom")`; `2` is not evaluated:
#guard match run "1, error(\"boom\"), 2" (.null : Lean.Json) with
  | .ok { outputs := xs, error? := some (.userError "boom") } => xs == [jNum 1]
  | _ => false

-- `try ... catch` keeps prior outputs and feeds the error message to the handler:
#guard match run "[try (1, error(\"boom\")) catch .]" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jArr [jNum 1, .str "boom"]]
  | .error _ => false
```

---

## 3. Direct AST constructors (`Expr`)

You can construct `Expr` directly without invoking the string parser — useful in verified code
and algebraic proofs:

```lean
private def gtTwo : Expr :=
  .pipe (.iter .identity false)
    (.select (.binOp .gt .identity (.lit (.number (Num.ofNat 2)))))

#guard eval Env.empty gtTwo (jArr [jNum 1, jNum 3, jNum 2, jNum 5]) ==
  Outcome.ok [jNum 3, jNum 5]
```

`Silmaril.Formats.Jq.Thms` proves the core algebraic laws directly on `Expr` and `Outcome`
(`Outcome.append_assoc`, `Outcome.bind_assoc`, `Outcome.bind_append`, `eval_pipe_identity_left`,
`eval_pipe_identity_right`, `eval_pipe_assoc`, `eval_comma_assoc`, `eval_pipe_comma_left`,
`eval_optional_error_none`, `eval_optional_outputs`, `eval_field_null`, `eval_select_true`,
`eval_select_false`, `eval_select_null`).

---

## 4. Generic `JsonCarrier` and concrete instances

`JsonCarrier V` abstracts over any JSON representation via `view : V → JsonView V` and the
six constructors `mkNull`, `mkBool`, `mkNumber`, `mkString`, `mkArray`, `mkObject`. Two
instances ship on `main`:

| Carrier | Instance | Key-order & string policy |
| --- | --- | --- |
| **`Lean.Json`** | `instJsonCarrierLeanJson` (also `LawfulJsonCarrier Lean.Json`) | `Lean.Json.obj` stores keys in sorted `Ord String` tree order, so `.[]` and `keys_unsorted` emit sorted order on `Lean.Json`. Compatible with `Silmaril.Cli.Jq.JsonCodec.QueryEngine`. |
| **`Silmaril.Formats.Json.Tree.Rfc`** (`Tree Decimal`) | `instJsonCarrierJsonTreeRfc` | Preserves object key insertion order for `keys_unsorted` (with last-wins deduplication on `mkObject`), while `keys` sorts. Unpaired UTF-16 surrogates in `Units` map to `U+FFFD` via `unitsToStringLossy`; scalar Unicode strings round-trip exactly. |

```lean
private def rfcDoc : Silmaril.Formats.Json.Tree.Rfc :=
  JsonCarrier.mkObject
    [ ("b", JsonCarrier.mkNumber (Num.ofNat 1)),
      ("a", JsonCarrier.mkNumber (Num.ofNat 2)) ]

-- `keys` sorts, while `keys_unsorted` preserves insertion order on `Json.Tree.Rfc`:
#guard match run "[keys, keys_unsorted]" rfcDoc with
  | .ok { outputs := [out], error? := none } =>
    eqVal out
      (JsonCarrier.mkArray
        [ JsonCarrier.mkArray [JsonCarrier.mkString "a", JsonCarrier.mkString "b"],
          JsonCarrier.mkArray [JsonCarrier.mkString "b", JsonCarrier.mkString "a"] ])
  | _ => false
```

---

## 5. Exact decimal policy (`Num`) and supported vs. unsupported syntax

### Exact decimal numbers (`Num`)

Numbers are represented as exact arbitrary-precision finite decimals `Num := { mantissa : Int,
exponent : Int }` (`mantissa * 10^exponent`), with exact comparison (`Num.cmp`), arithmetic
(`add`, `sub`, `mul`, `neg`), decimal long division (`div?`, bounded by `defaultDivPrecision := 16`
fractional digits for non-terminating quotients), truncated integer modulo (`mod?`, C-style
remainder with arbitrary-precision `Int` and no `int64` overflow), truncation toward zero
(`truncInt`, for array indexing `.[n]`), and floor/ceiling (`floorInt`/`ceilInt`, for slicing
`.[a:b]`). There is no IEEE-754 binary64 truncation, `NaN`, or `Infinity` (`0.1 + 0.2 == 0.3`
evaluates to `true`, while `1 / 3` truncates to `0.3333333333333333` at 16 fractional digits
rather than binary64 rounding).

### Feature scope (`featureChecklist`)

| Category | Status | Details |
| --- | --- | --- |
| Path & stream basics | Supported | `.`, `.foo`, `."foo"`, `.[q]`, `.[a:b]` / `.[a:]` / `.[:b]`, `.[]`, `?`, chained postfix forms, null propagation, negative indices, string slicing |
| Composition & precedence | Supported | `\|` (right-assoc) < `,` (left-assoc) < `//` (right-assoc) < `or` < `and` < comparisons < `+ -` < `* / %` < unary `-` < postfix |
| Literals & constructors | Supported | `null`, `true`, `false`, numbers, JSON strings (`\uXXXX` + surrogate pairs), `[q]` / `[]`, `{...}` (shorthand `{a}`/`{"a"}`, computed keys `{(e): v}`, `DictExpr` `\|` in values, Cartesian product, last-wins duplicate keys) |
| Control flow, comparisons & arithmetic | Diverges | `empty`, `select(f)`, `if ... then ... elif ... else ... end` (optional `else` defaults to `.`), `//`, short-circuit `and`/`or`, `not`, `try ... catch ...`, total order `== != < <= > >=` (`null < false < true < number < string < array < object`), overloaded `+ - * / %` and unary `-` (`/` splits strings; non-terminating `/` truncates at `defaultDivPrecision := 16` fractional digits instead of binary64) |
| Core builtins, variables & destructuring | Supported | `not`, `type`, `length`, `keys`, `keys_unsorted`, `values`, `has(k)`, `map(f)`, `first(f)`, `last(f)`, `reverse`, `error` / `error(msg)`, external `$name` lookup via `Env`, lexical binding & destructuring (`E as $x \| B`, `[...]`, `{...}`, `{$a}`, `{$a: pat}`, `{(k): pat}`, alternative destructuring `?//` with `null` defaults, lexical shadowing) |
| Stateful stream folds | Supported | `reduce E as P (init; update)` and `foreach E as P (init; update [; extract])` with full destructuring, multi-output updates/extracts, and `empty`-update `null` reset |
| Scoped user-defined filters (`def`) | Diverges | `def f: ...; ...` and `def f(a; $b): ...; ...`: supports arity overloading, lexical closures, shadowing, call-by-name filter params (`f`), call-by-value params (`$x`), and bounded recursion with explicit call-depth fuel (`defaultCallFuel := 64`; **not** unbounded recursion — exceeding fuel returns `EvalError.callDepthExceeded`) |
| Path tracking & updates (`JqPath`, `path`, `getpath`, `setpath`, `delpaths`, `del`, `\|=`, `=`, `+=`, `-=`, `*=`, `/=`, `%=`, `//=`) | Supported | Typed `JqPath := List PathSeg` (`PathSeg.field` / `PathSeg.index` / `PathSeg.slice`), `getPath` / `setPath` / `delPath` / `delPaths`, auto-vivification, null-padding, array slice splice/update/delete, reverse-order multi-deletion, `\|= empty` deletion, and original-root RHS for `=`/`+=`/`-=`/`*=`/`/=`/`%=`/`//=`. String slice updates/deletes are rejected matching `jq` 1.8.1 |
| Recursive descent (`..`, `recurse`, `recurse(f)`, `recurse(f; cond)`) with path tracking | Diverges | Pre-order DFS over containers integrated with `path(..)`, `.. \|= ...`, and `del(.. \| ...)`. Explicitly bounded by `defaultValueDepth` (`256`) for `..`/`recurse` (`recursePaths`/`recurseValues`) and `defaultCallFuel` (`64`) for `recurse(f)`/`recurse(f; cond)` (exceeding fuel returns `EvalError.callDepthExceeded`) |
| String interpolation (`"...\(expr)..."`, `@fmt "...\(expr)..."`) & `@format` filters | Diverges | Supports `@text`, `@json`, `@base64`, `@base64d`, `@uri`, `@urid`, `@html`, `@csv`, `@tsv`, `@sh`, arbitrary nesting, and multi-output stream expansion. **Divergences:** `@base64d`/`@urid` enforce strict UTF-8 (`String.fromUTF8?`), and `@json` (and `@text` on non-strings) renders exact `Num` decimals |
| Non-local labeled break (`label $x \| body`, `break $x`) | Diverges | Matches `jq` 1.8.1 stream truncation, nested labels, `foreach`/`reduce` break, and `try`/`catch`/`?` interaction (`EvalError.breakLabel`). **Divergence:** unbound `break $missing` is reported at runtime (`EvalError.breakLabel "missing"`, rendered as `"$*label-missing is not defined"`) rather than as a compile-time error |
| Shared-cursor stream pull (`input`, `inputs` via `Silmaril.Formats.Jq.Stream`) | Diverges | Pure cursor-threading API (`evalStream`, `runCompiledStream`, `runStream`, `runStreamLoop`) over `InputStream V := List (StreamItem V)` without importing `Silmaril.Cli`; wired into the CLI via `Silmaril.Apps.Jq.runFilterStream`. Pure per-value `eval` keeps `input`/`inputs` as `unknownBuiltin` |
| Numbers, `Lean.Json` key order, `Tree.Rfc` surrogates | Diverges | Exact `Num` decimals (no float64/`NaN`/`Infinity`; `/` caps non-terminating quotients at `defaultDivPrecision := 16` fractional digits; `%` truncates toward zero with arbitrary-precision `Int`); `Lean.Json` keys are always sorted; `Tree.Rfc` maps unpaired UTF-16 surrogates to `U+FFFD` |
| Unsupported `jq` 1.8.1 syntax | **Explicitly rejected** (`ParseError.unsupported`) | `module`/`import`/`include`, `$__loc__`, regexes, math/date/I/O builtins |

### Typed `JqPath` API, path builtins, and update/assignment operators

`Silmaril.Formats.Jq.Defs` exposes a typed path representation alongside the `jq` builtins and update
operators:

- **Typed path model**: `PathSeg` (`.field (key : String)` | `.index (idx : Int)` | `.slice (start? stop? : Option Num)`),
  `JqPath := List PathSeg`, JSON conversions `PathSeg.toJson` / `PathSeg.ofJson?` and
  `jqPathToJson` / `jqPathOfJson?`, and carrier-generic operations `getPath`, `setPath`, `delPath`,
  `delPaths` (with laws `getPath_nil`, `setPath_nil`, `delPath_nil`, `delPaths_nil`,
  `getPath_slice_null`, `setPath_slice_string_err`, `delPath_slice_string_err` in
  `Silmaril.Formats.Jq.Thms`).
- **Slice path representation (`PathSeg.slice`)**:
  - Serializes as `{"start": a, "end": b}` with omitted bounds encoded as `null` (`path(.[1:])` →
    `[{"start":1,"end":null}]`, `path(.[:2])` → `[{"start":null,"end":2}]`).
  - `PathSeg.ofJson?` requires **both** `"start"` and `"end"` keys (each a number or `null`);
    partial objects like `{"start":1}` or `{}` are rejected with a runtime `typeError` (matching
    `jq` 1.8.1).
  - Fractional/negative bounds follow `jq` 1.8.1 via `sliceBounds` (`floorInt` on start, `ceilInt`
    on end, clamped to `[0, len]` with `hi < lo` clamped to `lo`).
- **Path builtins**: `path(p)`, `getpath(p)` (supports array, string, and `null` slice reads),
  `setpath(p; v)` (object/array auto-vivification, null-padding, negative index updates, and array
  slice splicing), `delpaths(ps)` (reverse-order multi-index and multi-slice deletion), and `del(p)`.
- **Update and assignment**:
  - `p |= f` evaluates `f` on each target value at `p`; when `f` yields `empty`, that path is **deleted**
    (matching `jq` 1.8.1 `.a |= empty`, `.[1:3] |= empty`, and `.[] |= (if ... then empty else ... end)`).
  - `p = rhs` and compound `+=`, `-=`, `*=`, `/=`, `%=`, `//=` evaluate `rhs` against the
    **original root** input (and support multi-output `rhs` streams for `=`).
  - Array slice updates support shrinking/growing splices (`.[1:3] = [99]`, `.[1:3] = [8,9,10]`),
    in-place slice transforms (`.[1:3] |= reverse`), negative bounds (`[-2:]`), multi-slice
    deletions (`del(.[0:1], .[2:4])`), and nested slice-then-index paths (`.[1:3][0] = 99`,
    `del(.[1:3][0])`).
- **String update errors & boundaries**: matching `jq` 1.8.1, `getpath` / `path` work on string
  slices (`"abcdef"[1:4]`), but mutating string slices fails with `EvalError.typeError`:
  - `.[1:3] = "XY"` → `"Cannot update string slices"` (`setPath_slice_string_err`).
  - `del(.[1:3])` on a string → `"Cannot delete fields from string"` (`delPath_slice_string_err`).
  - Assigning a non-array to an array slice (`.[1:3] = 99`) → `"A slice of an array can only be assigned another array"`.

```lean
-- Typed `JqPath` API directly on `Lean.Json`:
#guard getPath (jObj [("a", jArr [jNum 10, jNum 20])]) [.field "a", .index 1] ==
  Outcome.pure (jNum 20)
#guard setPath (jObj []) [.field "a", .index 0] (jNum 7) ==
  Outcome.pure (jObj [("a", jArr [jNum 7])])
#guard delPaths (jArr [jNum 10, jNum 20, jNum 30]) [[.index 0], [.index 2]] ==
  Outcome.pure (jArr [jNum 20])

-- `path`, `getpath`, `setpath`, `delpaths`, `del`:
#guard match run "path(.a[1])" (jObj [("a", jArr [jNum 10, jNum 20])]) with
  | .ok out => out == Outcome.ok [jArr [.str "a", jNum 1]]
  | .error _ => false
#guard match run "setpath([\"a\", 1]; 9)" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jObj [("a", jArr [.null, jNum 9])]]
  | .error _ => false
#guard match run "del(.[0], .[2])" (jArr [jNum 10, jNum 20, jNum 30]) with
  | .ok out => out == Outcome.ok [jArr [jNum 20]]
  | .error _ => false

-- Update `|=` (including `|= empty` deletion) and original-root `=` / `+=` / `/=` / `%=` / `//=`:
#guard match run ".[] |= (if . == 2 then empty else . * 10 end)" (jArr [jNum 1, jNum 2, jNum 3]) with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 30]]
  | .error _ => false
#guard match run ".a = .b" (jObj [("a", jNum 1), ("b", jNum 2)]) with
  | .ok out => out == Outcome.ok [jObj [("a", jNum 2), ("b", jNum 2)]]
  | .error _ => false
#guard match run ".a //= .b" (jObj [("a", .null), ("b", jNum 5)]) with
  | .ok out => out == Outcome.ok [jObj [("a", jNum 5), ("b", jNum 5)]]
  | .error _ => false

-- Typed slice paths (`{"start": ..., "end": ...}`), array splice updates/deletes, nested paths, and errors:
#guard match run "path(.[1:])" (jArr [jNum 10, jNum 20, jNum 30, jNum 40]) with
  | .ok out => out == Outcome.ok [jArr [jObj [("start", jNum 1), ("end", .null)]]]
  | .error _ => false
#guard match run ".[1:3] |= reverse" (jArr [jNum 10, jNum 20, jNum 30, jNum 40]) with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 30, jNum 20, jNum 40]]
  | .error _ => false
#guard match run ".[1:3] |= empty" (jArr [jNum 10, jNum 20, jNum 30, jNum 40]) with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 40]]
  | .error _ => false
#guard match run ".[1:3][0] = 99" (jArr [jNum 10, jNum 20, jNum 30, jNum 40]) with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 99, jNum 30, jNum 40]]
  | .error _ => false
#guard match run "del(.[1:3][0])" (jArr [jNum 10, jNum 20, jNum 30, jNum 40]) with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 30, jNum 40]]
  | .error _ => false
#guard match run ".[1:3] = \"XY\"" (Lean.Json.str "abcdef") with
  | .ok { outputs := [], error? := some (.typeError "Cannot update string slices") } => true
  | _ => false
#guard match run "del(.[1:3])" (Lean.Json.str "abcdef") with
  | .ok { outputs := [], error? := some (.typeError "Cannot delete fields from string") } => true
  | _ => false
#guard match run ".[1:3] = 99" (jArr [jNum 10, jNum 20, jNum 30, jNum 40]) with
  | .ok { outputs := [], error? := some (.typeError "A slice of an array can only be assigned another array") } => true
  | _ => false

-- Kernel-checked `.[1:3] = [99]` via `jq_eval`:
example :
    eval Env.empty jq".[1:3] = [99]"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 10),
          JsonCarrier.mkNumber (Num.ofNat 20),
          JsonCarrier.mkNumber (Num.ofNat 30),
          JsonCarrier.mkNumber (Num.ofNat 40) ]) =
    Outcome.pure (JsonCarrier.mkArray (V := Lean.Json)
      [ JsonCarrier.mkNumber (Num.ofNat 10),
        JsonCarrier.mkNumber (Num.ofNat 99),
        JsonCarrier.mkNumber (Num.ofNat 40) ]) := by
  jq_eval
```

### Division (`/`), modulo (`%`), string splitting, and `/=`, `%=` assignments

- **Numeric division (`Num.div?`) and precision/capping policy**:
  - Terminating decimal quotients within **`defaultDivPrecision := 16`** fractional digits are
    computed **exactly** (`10 / 4 = 2.5`, `1 / 8 = 0.125`, `-7 / 2 = -3.5`).
  - Non-terminating decimal quotients (such as `1 / 3`) **truncate** at `defaultDivPrecision`
    (`16`) fractional digits (`0.3333333333333333`) — explicitly **not** IEEE-754 binary64
    rounding.
- **Truncated integer modulo (`Num.mod?`)**: truncates both operands toward zero and returns the
  C-style remainder carrying the dividend's sign (`10 % 3 = 1`, `-10 % 3 = -1`, `10 % -3 = 1`,
  `5.9 % 2.1 = 1`), using arbitrary-precision `Int` (no `int64` overflow).
- **Zero-divisor behavior**: `x / 0` returns `EvalError.typeError "number and number cannot be
  divided because the divisor is zero"`, and `x % y` where `truncInt y == 0` (including `10 % 0`
  and `10 % 0.5`) returns `EvalError.typeError "number and number cannot be divided (remainder)
  because the divisor is zero"`.
- **String splitting (`/`) and assignments (`/=`, `%=`)**: `"a,b,c" / ","` splits into
  `["a", "b", "c"]` (with `"" / "," = []` and `"abc" / "" = ["a", "b", "c"]` matching `jq` 1.8.1);
  `.a /= 4`, `.a %= 3`, and `.a /= ","` follow the same overloaded `/` and `%` rules with
  original-root RHS evaluation.

```lean
-- Exact terminating division, capped non-terminating division (`defaultDivPrecision := 16`), and zero divisor:
#guard match run "[10 / 4, 1 / 8, -7 / 2]" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jArr [.num ⟨25, 1⟩, .num ⟨125, 3⟩, .num ⟨-35, 1⟩]]
  | .error _ => false
#guard match run "1 / 3" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [.num ⟨3333333333333333, 16⟩]
  | .error _ => false
#guard match run "1 / 0" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.typeError _) } => true
  | _ => false

-- Truncated integer modulo (`%`), zero divisor, string splitting (`/`), and `/=`, `%=`:
#guard match run "[10 % 3, -10 % 3, 5.9 % 2.1]" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jArr [jNum 1, jNum (-1), jNum 1]]
  | .error _ => false
#guard match run "10 % 0" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.typeError _) } => true
  | _ => false
#guard match run "[\"a,b,c\" / \",\", \"abc\" / \"\", \"\" / \",\"]" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jArr [jArr [.str "a", .str "b", .str "c"],
                                        jArr [.str "a", .str "b", .str "c"],
                                        jArr []]]
  | .error _ => false
#guard match run ".a /= 4" (jObj [("a", jNum 10)]) with
  | .ok out => out == Outcome.ok [jObj [("a", .num ⟨25, 1⟩)]]
  | .error _ => false
#guard match run ".a %= 3" (jObj [("a", jNum 10)]) with
  | .ok out => out == Outcome.ok [jObj [("a", jNum 1)]]
  | .error _ => false
#guard match run ".a /= \",\"" (jObj [("a", .str "x,y")]) with
  | .ok out => out == Outcome.ok [jObj [("a", jArr [.str "x", .str "y"])]]
  | .error _ => false

-- Kernel-checked `10 / 4` and `10 % 3` via `jq_eval`:
example :
    eval Env.empty jq"10 / 4" (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) ⟨25, -1⟩) := by
  jq_eval

example :
    eval Env.empty jq"10 % 3" (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 1)) := by
  jq_eval
```

### Recursive descent (`..`, `recurse`, `recurse(f)`, `recurse(f; cond)`) and explicit bounds

- **Container descent (`..` / `recurse`)**: `..` parses to `.builtin "recurse" []` and performs
  pre-order DFS over arrays and objects (`recurseValues` / `recursePaths`), integrated with
  path tracking (`path(..)`, `(.. | select(...)) |= ...`, `del(.. | select(...))`).
- **Explicit depth bound (`defaultValueDepth := 256`)**: `..` and `recurse` descend up to
  `defaultValueDepth` (`256`) container levels (stopping recursion at depth 0 while still emitting
  the node itself).
- **Custom step recursion (`recurse(f)`, `recurse(f; cond)`)**: pre-order recursion applying `f`
  (and optional predicate `cond`, emitting the initial input first and recursing only on step
  outputs where `cond` is truthy), bounded by **`defaultCallFuel := 64`** (`runRecurse1` /
  `runRecurse2`). Exceeding fuel stops and returns `EvalError.callDepthExceeded "recurse" 1` (or `2`),
  preserving any outputs emitted prior to exhaustion.

```lean
-- Recursive descent (`..` / `recurse`) + path tracking (`path(..)`, `|=`, `del`):
#guard match run "[.. | select(type == \"number\")]"
    (jObj [("a", jArr [jNum 1, jObj [("b", jNum 2)]])]) with
  | .ok out => out == Outcome.ok [jArr [jNum 1, jNum 2]]
  | .error _ => false

#guard match run "[path(..)]" (jObj [("a", jArr [jNum 1, jNum 2])]) with
  | .ok out => out == Outcome.ok [jArr [jArr [], jArr [.str "a"], jArr [.str "a", jNum 0], jArr [.str "a", jNum 1]]]
  | .error _ => false

#guard match run "(.. | select(type == \"number\")) |= . * 10"
    (jObj [("a", jArr [jNum 1, jObj [("b", jNum 2)]])]) with
  | .ok out => out == Outcome.ok [jObj [("a", jArr [jNum 10, jObj [("b", jNum 20)]])]]
  | .error _ => false

#guard match run "del(.. | select(. == null))"
    (jObj [("a", jNum 1), ("b", .null), ("c", jObj [("d", .null), ("e", jNum 2)])]) with
  | .ok out => out == Outcome.ok [jObj [("a", jNum 1), ("c", jObj [("e", jNum 2)])]]
  | .error _ => false

-- `recurse(f; cond)` within `defaultCallFuel` (64), and explicit `callDepthExceeded` on non-termination:
#guard match run "[recurse(. + 1; . <= 4)]" (jNum 1) with
  | .ok out => out == Outcome.ok [jArr [jNum 1, jNum 2, jNum 3, jNum 4]]
  | .error _ => false

#guard match run "recurse(. + 1)" (jNum 0) with
  | .ok { outputs := _, error? := some (.callDepthExceeded "recurse" 1) } => true
  | _ => false

-- Kernel-checked `[path(..)]` via `jq_eval`:
example :
    eval Env.empty jq"[path(..)]"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2) ]) =
    Outcome.pure (JsonCarrier.mkArray (V := Lean.Json)
      [ JsonCarrier.mkArray (V := Lean.Json) [],
        JsonCarrier.mkArray (V := Lean.Json) [JsonCarrier.mkNumber (Num.ofNat 0)],
        JsonCarrier.mkArray (V := Lean.Json) [JsonCarrier.mkNumber (Num.ofNat 1)] ]) := by
  jq_eval
```

### String interpolation (`\(...)`) and `@format` filters

- **Supported format filters**: `@text`, `@json`, `@base64`, `@base64d`, `@uri`, `@urid`, `@html`,
  `@csv`, `@tsv`, and `@sh`. Unknown `@name` filters return `EvalError.typeError "<name> is not a
  valid format"` at evaluation time.
- **Nesting and stream semantics**:
  - `"...\(expr)..."` desugars to string `+` over literal parts and `expr | @text` (or `expr | @fmt`
    when prefixed as `@fmt "...\(expr)..."`). Literal text outside `\(...)` is left unescaped
    (e.g. `@uri "a b"` evaluates to `"a b"`, while `@uri "q=\(.q)"` URI-encodes only `.q`).
  - Interpolated expressions can be arbitrarily nested (`"a=\("b=\(.x)")"`) and multi-output
    expressions expand as a stream (`["x=\(1, 2)"]` → `["x=1", "x=2"]`).
- **Explicit divergences from upstream `jq` 1.8.1**:
  - **Strict UTF-8 decoding**: `@base64d` and `@urid` decode bytes with Lean's `String.fromUTF8?`
    and return a runtime `typeError` on invalid UTF-8 byte sequences.
  - **Exact decimal & carrier rendering**: `@json` (and `@text` on non-strings) renders exact `Num`
    decimals without IEEE-754 float64 rounding, and follows the carrier's object key order (sorted
    on `Lean.Json`, insertion order on `Json.Tree.Rfc`).

```lean
-- String interpolation (multi-output stream expansion, nesting, and `@fmt "..."` prefix):
#guard match run "[\"x=\\(1, 2)\"]" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jArr [.str "x=1", .str "x=2"]]
  | .error _ => false
#guard match run "\"a=\\(\"b=\\(.x)\")\"" (jObj [("x", jNum 1)]) with
  | .ok out => out == Outcome.ok [.str "a=b=1"]
  | .error _ => false
#guard match run "@uri \"https://example.com/?q=\\(.q)\"" (jObj [("q", .str "a b&c")]) with
  | .ok out => out == Outcome.ok [.str "https://example.com/?q=a%20b%26c"]
  | .error _ => false
#guard match run "@uri \"a b\"" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [.str "a b"]
  | .error _ => false

-- Representative `@format` filters (`@json`, `@base64`/`@base64d`, `@html`, `@csv`, `@tsv`, `@sh`):
#guard match run "@base64 | @base64d" (.str "hi" : Lean.Json) with
  | .ok out => out == Outcome.ok [.str "hi"]
  | .error _ => false
#guard match run "@csv" (jArr [jNum 1, .str "a,b", .str "c\"d", .null, .bool true]) with
  | .ok out => out == Outcome.ok [.str "1,\"a,b\",\"c\"\"d\",,true"]
  | .error _ => false
#guard match run "@sh" (jArr [jNum 1, .str "a b", .str "it's"]) with
  | .ok out => out == Outcome.ok [.str "1 'a b' 'it'\\''s'"]
  | .error _ => false

-- Kernel-checked interpolation and `@html` via `jq_eval`:
example :
    eval Env.empty jq"\"hi \\(.)\"" (JsonCarrier.mkString (V := Lean.Json) "jq") =
    Outcome.pure (JsonCarrier.mkString (V := Lean.Json) "hi jq") := by
  jq_eval

example :
    eval Env.empty jq"@html" (JsonCarrier.mkString (V := Lean.Json) "<a>&b") =
    Outcome.pure (JsonCarrier.mkString (V := Lean.Json) "&lt;a&gt;&amp;b") := by
  jq_eval
```

### Non-local labeled break (`label $x | body`, `break $x`)

- **Early stream termination**: `label $x | body` evaluates `body` and intercepts
  `EvalError.breakLabel "x"`, returning all outputs emitted before the `break` and discarding the
  remainder of the stream (`[label $out | (1, 2, break $out, 3)]` → `[1, 2]`). Works inside
  `foreach` and `reduce` as well as `try ... catch ...` and `?` (matching `jq` 1.8.1: `try` catches
  `break` and `?` suppresses it while preserving prior outputs).
- **Nested scoping**: breaking to an outer label unwinds through inner `label` scopes that do not
  match the target name (`[label $a | (1, (label $b | (2, break $a, 3)), 4)]` → `[1, 2]`).
  `Silmaril.Formats.Jq.Thms.eval_label_break_self` proves `eval env (.label name (.breakLabel name)) v = Outcome.empty`.
- **Compile-time vs. runtime unbound-break divergence**: upstream `jq` 1.8.1 rejects an unbound
  `break $missing` at **compile time** (exit 3). `Silmaril.Formats.Jq` parses `break $missing` to
  `.breakLabel "missing"` and reports it at **runtime** as `EvalError.breakLabel "missing"`
  (rendered as `"$*label-missing is not defined"`).

```lean
-- Labelled early termination, `foreach`/`reduce` break, nested labels, and `try`/`?` interaction:
#guard match run "[label $out | (1, 2, break $out, 3)]" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jArr [jNum 1, jNum 2]]
  | .error _ => false
#guard match run
    "[label $out | foreach [1,2,3,4][] as $x (0; . + $x; if . > 4 then break $out else . end)]"
    (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jArr [jNum 1, jNum 3]]
  | .error _ => false
#guard match run "[label $a | (1, (label $b | (2, break $a, 3)), 4)]" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jArr [jNum 1, jNum 2]]
  | .error _ => false
#guard match run "[label $out | try (1, break $out, 2) catch \"caught\"]" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jArr [jNum 1, .str "caught"]]
  | .error _ => false

-- Unbound `break $missing` is a runtime `EvalError.breakLabel` (divergence from jq 1.8.1 compile error):
#guard match run "break $missing" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.breakLabel "missing") } => true
  | _ => false

-- Kernel-checked `[label $out | (1, 2, break $out, 3)]` via `jq_eval`:
example :
    eval Env.empty jq"[label $out | (1, 2, break $out, 3)]"
      (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkArray (V := Lean.Json)
      [ JsonCarrier.mkNumber (Num.ofNat 1),
        JsonCarrier.mkNumber (Num.ofNat 2) ]) := by
  jq_eval
```

### Shared-cursor `input` / `inputs` API (`Silmaril.Formats.Jq.Stream`)

Pure per-value `eval` / `run` in `Silmaril.Formats.Jq.Defs` deliberately keeps `input` and `inputs`
as `EvalError.unknownBuiltin`. Stream-pull evaluation lives in a separate pure module,
`Silmaril.Formats.Jq.Stream` (with no `Formats → Cli` dependency):

- **Types**:
  - `StreamItem V := .value (v : V) | .parseError (msg : String)`
  - `InputStream V := List (StreamItem V)` (one shared cursor threaded sequentially — never copied per branch)
  - `StreamOutcome V := { outcome : Outcome V, rest : InputStream V }`
- **Entry points**:
  - `evalStreamFuel (fuel : Nat) env e v s` / `evalStream env e v s` (uses `defaultCallFuel := 64`)
  - `runCompiledStream (c : Compiled) v s (env := Env.empty)` (CLI bridge seam)
  - `runStream (src : String) v s (env := Env.empty) : Except ParseError (StreamOutcome V)` (e.g., `-n` passes `v := .null`)
  - `runStreamLoop (c : Compiled) s (env := Env.empty)` (top-level non-`-n` consumption loop, bounded by `s.length` steps)
  - `mayPullStream (e : Expr) : Bool` (conservative static check for any 0-arity `input`/`inputs` call in `e`, including inside `def` bodies, untaken branches, and filter arguments; gates `-n` input loading in `Silmaril.Apps.Jq`)
- **Cursor & error semantics**:
  - `input` pops one item: `.value x :: rest` → `StreamOutcome.pure x rest`; `.parseError msg :: rest` →
    `StreamOutcome.fail (.inputParseError msg) rest`; `[]` → `StreamOutcome.fail .inputEof []`
    (`EvalError.inputEof.render = "break"`, matching `jq` 1.8.1).
  - `inputs | rhs` (and `reduce` / `foreach` over `inputs`) pulls **lazily** one item at a time, so
    early `break` leaves unpulled items in `rest` for later `input` calls.
  - Non-piped `inputs` (e.g. `[inputs]`, `try inputs catch .`) pulls remaining `.value` items until
    EOF or the first `.parseError` (preserving prior values and leaving items after the error in `rest`).
  - Core laws in `Silmaril.Formats.Jq.Stream`: `evalStream_identity`, `evalStream_empty`,
    `evalStream_input_value`, `evalStream_input_eof`, `evalStream_input_parseError`, and
    `evalStream_comma_threads_cursor`.
- **Limitations & CLI status**:
  - **CLI bridge (`Silmaril.Apps.Jq`)**: `Silmaril.Apps.Jq.queryEngine` wires
    `runFilterStream := some runFilterStream` (`queryEngine_runFilterStream_some` /
    `backend_runFilterStream_some`) and `usesStreamPull cf := mayPullStream cf.compiled.expr`,
    enabling `input`/`inputs` across `-n`, `-R`, `-Rs`, `-s`, multi-file, and non-`-n` runs.
    Under `-n`, plain non-pulling filters skip input loading entirely, while filters with possible
    pulls (including untaken branches or `def` bodies) still load conservatively upfront — see
    [`jq-cli.md` Section 5](jq-cli.md#5-end-to-end-concrete-bridge-silmarilappsjq) and regression
    examples in [`Silmaril/Apps/Jq/Examples.lean`](../../../Silmaril/Apps/Jq/Examples.lean) and
    [`Silmaril/Formats/Jq/StreamExamples.lean`](../../../Silmaril/Formats/Jq/StreamExamples.lean).
  - **Pure-lifted subexpressions**: path LHS expressions (`path(p)`, `del(p)`, `lhs |= ...` /
    `lhs = ...` path resolution) and `recurse(f)` / `recurse(f; cond)` step filters currently
    delegate to pure `evalPathsWith` / `evalWithCall`, so `input`/`inputs` inside those positions is
    not cursor-threaded.

```lean
open Silmaril.Formats.Jq.Stream

-- Shared cursor across `,`, binary `+`, constructors, and `try/catch`:
#guard match runStream "input, input" (.null : Lean.Json)
    [.value (jNum 1), .value (jNum 2), .value (jNum 3)] with
  | .ok r => r == StreamOutcome.ok [jNum 1, jNum 2] [.value (jNum 3)]
  | .error _ => false

#guard match runStream "input + input" (.null : Lean.Json)
    [.value (jNum 1), .value (jNum 2), .value (jNum 3)] with
  | .ok r => r == StreamOutcome.ok [jNum 3] [.value (jNum 3)]
  | .error _ => false

-- Lazy `inputs | ...` with `label`/`break` leaves unpulled `4` in the shared cursor:
#guard match runStream
    "([label $out | inputs | if . > 2 then break $out else . end]), input"
    (.null : Lean.Json)
    [.value (jNum 1), .value (jNum 2), .value (jNum 3), .value (jNum 4)] with
  | .ok r => r == StreamOutcome.ok [jArr [jNum 1, jNum 2], jNum 4] []
  | .error _ => false

-- EOF (`inputEof` renders `"break"`) and `.parseError` tail preservation:
#guard match runStream "try input catch ." (.null : Lean.Json) [] with
  | .ok r => r == StreamOutcome.ok [.str "break"] []
  | .error _ => false

#guard match runStream "try inputs catch ." (.null : Lean.Json)
    [.value (jNum 1), .parseError "bad token", .value (jNum 2)] with
  | .ok r => r == StreamOutcome.ok [jNum 1, .str "bad token"] [.value (jNum 2)]
  | .error _ => false

-- Top-level non-`-n` consumption loop (`runStreamLoop`):
#guard match compile "[., input]" with
  | .ok c =>
    runStreamLoop c [.value (jNum 1), .value (jNum 2), .value (jNum 3), .value (jNum 4)] ==
      StreamOutcome.ok [jArr [jNum 1, jNum 2], jArr [jNum 3, jNum 4]] []
  | .error _ => false
```

```lean
-- Generator + lexical binding (`as`) and alternative destructuring (`?//`):
#guard match run "(1, 2) as $x | $x * 10" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jNum 10, jNum 20]
  | .error _ => false

#guard match run ". as {a: $x} ?// [$x, $y] | [$x, $y]" (jObj [("a", jNum 9)]) with
  | .ok out => out == Outcome.ok [jArr [jNum 9, .null]]
  | .error _ => false

-- Stateful stream folds (`reduce` and `foreach`), kernel-checked with `jq_eval`:
example :
    eval Env.empty jq"reduce .[] as $x (0; . + $x)"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkNumber (Num.ofNat 3) ]) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 6)) := by
  jq_eval

example :
    eval Env.empty jq"[foreach .[] as $x (0; . + $x)]"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkNumber (Num.ofNat 3) ]) =
    Outcome.pure (JsonCarrier.mkArray (V := Lean.Json)
      [ JsonCarrier.mkNumber (Num.ofNat 1),
        JsonCarrier.mkNumber (Num.ofNat 3),
        JsonCarrier.mkNumber (Num.ofNat 6) ]) := by
  jq_eval

-- Scoped `def` (filter param, bounded recursion within `defaultCallFuel` = 64, and `jq_eval`):
#guard match run "def apply(f): f | f; apply(. + 1)" (jNum 5) with
  | .ok out => out == Outcome.ok [jNum 7]
  | .error _ => false

#guard match run "def fact: if . <= 1 then 1 else . * ((. - 1) | fact) end; fact" (jNum 5) with
  | .ok out => out == Outcome.ok [jNum 120]
  | .error _ => false

#guard match run "def loop: loop; loop" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.callDepthExceeded "loop" 0) } => true
  | _ => false

example :
    eval Env.empty jq"def addn($n): . + $n; addn(3)"
      (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 5)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 8)) := by
  jq_eval

#guard match run "0.1 + 0.2 == 0.3" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [.bool true]
  | .error _ => false

#guard match parse "include \"m\"; ." with
  | .error (.unsupported "include directive") => true
  | _ => false
#guard match parse ".a |= . + 1" with
  | .error (.unsupported "update/assignment operator (|=)") => true
  | _ => false
#guard match parse ".." with
  | .error (.unsupported "recursive descent (..)") => true
  | _ => false
#guard match parse "$__loc__" with
  | .error (.unsupported "$__loc__") => true
  | _ => false
```

---

## 6. Scoped macros (`jq"..."`, `jq_cert"..."`), `jq_eval` tactic, caching, and `@[jq_eval]`

Import `Silmaril.Formats.Jq.Tactic` (which re-exports `Syntax`, `Simp`, and `Thms`) and open the
scoped syntax with `open scoped Silmaril.Formats.Jq.Syntax`:

- **`jq"<filter>"`**: parses `<filter>` at elaboration time using `Silmaril.Formats.Jq.compile`,
  reporting lex/syntax/unsupported errors at the string literal. Elaborates to `Expr` by default,
  or `Compiled` when `Compiled` is expected. No whitespace is allowed between `jq` and `"`.
- **`jq_cert"<filter>"`**: elaborates to a `ParsedQuery := { compiled : Compiled, parse_eq :
  parse compiled.source = .ok compiled.expr }` whose `parse_eq` proof is kernel-checked by `rfl`.
- **`jq_eval` / `jq_eval [h1, h2, ...]`**: kernel-checked evaluation tactic (standard axioms
  only) backed by the extensible `@[jq_eval]` simp set.
- **Reusable cache theorems**:
  - *Parse cache*: `ParsedQuery.run_eq` / `run_of_parse` rewrite `run src v` to `.ok (eval ...)`
    without re-parsing in the kernel.
  - *Sub-filter evaluation cache*: `eval_pipe_cached`, `eval_pipe_cached_pure`,
    `eval_comma_cached_left`, `eval_array_cached`, `eval_select_cached_true`, and
    `eval_select_cached_false` reuse an already-proved sub-filter equation in larger queries.
- **Opt-in extension hooks**:
  - Tag reusable cached evaluation theorems or custom `JsonCarrier` view equations with
    `@[jq_eval]` so plain `jq_eval` applies them automatically.
  - Pass local hypotheses or custom carrier view lemmas on the fly via `jq_eval [hView, hNum]`.

```lean
import Silmaril.Formats.Jq.Tactic

open Silmaril.Formats.Jq
open scoped Silmaril.Formats.Jq.Syntax

-- Scoped `jq"..."` (`Expr` by default, `Compiled` when expected) and `jq_cert"..."`:
private def compiledPipe : Compiled := jq".a, .b | .x"
private def certMapAdd : ParsedQuery := jq_cert"map(. + 10)"

example : compiledPipe.source = ".a, .b | .x" := rfl
private theorem certMapAdd_parse : parse "map(. + 10)" = .ok certMapAdd.compiled.expr :=
  certMapAdd.parse_eq

-- Kernel-checked evaluation via `jq_eval`:
private theorem eval_map_add :
    eval Env.empty jq"map(. + 10)"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkNumber (Num.ofNat 3) ]) =
    Outcome.pure (JsonCarrier.mkArray (V := Lean.Json)
      [ JsonCarrier.mkNumber (Num.ofNat 11),
        JsonCarrier.mkNumber (Num.ofNat 12),
        JsonCarrier.mkNumber (Num.ofNat 13) ]) := by
  jq_eval

-- Parse-cache reuse (`run_of_parse certMapAdd_parse`) avoids re-parsing in `run`:
example :
    run "map(. + 10)"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkNumber (Num.ofNat 3) ]) =
    .ok (Outcome.pure (JsonCarrier.mkArray (V := Lean.Json)
      [ JsonCarrier.mkNumber (Num.ofNat 11),
        JsonCarrier.mkNumber (Num.ofNat 12),
        JsonCarrier.mkNumber (Num.ofNat 13) ])) := by
  rw [run_of_parse certMapAdd_parse]
  exact congrArg Except.ok eval_map_add

-- Sub-filter eval-cache reuse (`eval_pipe_cached` + `jq_eval`):
private theorem cached_gt_one :
    eval Env.empty jq".[] | select(. > 1)"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkNumber (Num.ofNat 3) ]) =
    Outcome.ok
      [ JsonCarrier.mkNumber (Num.ofNat 2),
        JsonCarrier.mkNumber (Num.ofNat 3) ] := by
  jq_eval

example :
    eval Env.empty jq"(.[] | select(. > 1)) | . + 10"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkNumber (Num.ofNat 3) ]) =
    Outcome.ok
      [ JsonCarrier.mkNumber (Num.ofNat 12),
        JsonCarrier.mkNumber (Num.ofNat 13) ] := by
  rw [eval_pipe_cached cached_gt_one]
  jq_eval

-- Opt-in global hook (`@[jq_eval]`) and local hook (`jq_eval [hView, hNum]`):
@[jq_eval] private theorem cached_const_seven :
    eval Env.empty jq"1 + 2 * 3" (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 7)) := by
  jq_eval

example :
    eval Env.empty jq"(1 + 2 * 3) | . + 1" (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 8)) := by
  jq_eval

example {V : Type} [JsonCarrier V] [LawfulJsonCarrier V] (rec : V)
    (hView : JsonCarrier.view rec =
      .object [("a", JsonCarrier.mkNumber (Num.ofNat 4))])
    (hNum : ∀ n, JsonCarrier.view (JsonCarrier.mkNumber (V := V) n) = .number n) :
    eval (Env.empty (V := V)) jq".a + 1" rec =
    Outcome.pure (JsonCarrier.mkNumber (V := V) (Num.ofNat 5)) := by
  jq_eval [hView, hNum]
```

---

## 7. Public API summary

| Module | Key declarations |
| --- | --- |
| [`Silmaril.Formats.Jq.Defs`](../../../Silmaril/Formats/Jq/Defs.lean) | `jqVersion`, `featureChecklist`, `Num` (`ofInt`, `ofNat`, `cmp`, `equiv`, `add`, `sub`, `mul`, `truncInt`, `floorInt`, `ceilInt`, `toLeanJsonNumber`, `ofLeanJsonNumber`, `toDecimal`, `ofDecimal`), `JsonView`, `JsonCarrier`, `LawfulJsonCarrier`, `instJsonCarrierLeanJson`, `instJsonCarrierJsonTreeRfc`, `typeName`, `isFalsy`, `compareVal`, `eqVal`, `Literal`, `BinOp`, `ObjKey`, `ObjEntry`, `Expr`, `Token`, `ParseError`, `tokenize`, `parse`, `EvalError`, `Outcome` (`ok`, `pure`, `empty`, `fail`, `append`, `flatMapList`, `bind`, `suppressError`), `Env`, `eval`, `Compiled`, `compile`, `runCompiled`, `run` |
| [`Silmaril.Formats.Jq.Thms`](../../../Silmaril/Formats/Jq/Thms.lean) | `Outcome.*` monoid/bind laws, `eval_*` algebraic laws, `instLawfulJsonCarrierLeanJson`, `treeRfc_view_*`, `parse_*` precedence and explicit `ParseError.unsupported` theorems |
| [`Silmaril.Formats.Jq.Syntax`](../../../Silmaril/Formats/Jq/Syntax.lean) | `ParsedQuery`, scoped `jq"..."` and `jq_cert"..."` compile-time query macros (`open scoped Silmaril.Formats.Jq.Syntax`) |
| [`Silmaril.Formats.Jq.Simp`](../../../Silmaril/Formats/Jq/Simp.lean) & [`Tactic`](../../../Silmaril/Formats/Jq/Tactic.lean) | `@[jq_eval]` extensible simp set, `jq_eval` / `jq_eval [...]` kernel tactic, parse/eval cache theorems (`run_of_parse`, `ParsedQuery.run_eq`, `eval_pipe_cached`, `eval_pipe_cached_pure`, `eval_comma_cached_left`, `eval_array_cached`, `eval_select_cached_true`, `eval_select_cached_false`) |
| [`Silmaril.Formats.Jq.Examples`](../../../Silmaril/Formats/Jq/Examples.lean) & [`SyntaxExamples`](../../../Silmaril/Formats/Jq/SyntaxExamples.lean) | Executable `#guard` query examples and kernel-checked `jq"..."`/`jq_cert"..."`/`jq_eval`/cache/hook examples |
| [`Silmaril.Formats.Jq.DocExamples`](../../../Silmaril/Formats/Jq/DocExamples.lean) | Runnable examples backing this page |
