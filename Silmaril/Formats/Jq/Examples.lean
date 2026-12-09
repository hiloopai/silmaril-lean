module

import Silmaril.Formats.Jq.Thms
meta import Silmaril.Formats.Jq.Defs

/-!
# Examples and executable tests for `Silmaril.Formats.Jq`

Cross-checked against `jq` on both `Lean.Json` and `Silmaril.Formats.Json.Tree.Rfc`.

A Silmaril addition.
-/

namespace Silmaril.Formats.Jq.Examples

open Silmaril.Formats.Jq

private def jNum (n : Int) : Lean.Json := Lean.Json.num (Lean.JsonNumber.fromInt n)
private def jArr (xs : List Lean.Json) : Lean.Json := Lean.Json.arr xs.toArray
private def jObj (kvs : List (String × Lean.Json)) : Lean.Json := Lean.Json.mkObj kvs

private def runOkLean (src : String) (v : Lean.Json) (env : Env Lean.Json := Env.empty) :
    Option (List Lean.Json) :=
  match run src v env with
  | .ok { outputs := xs, error? := none } => some xs
  | _ => none

/-! ## Precedence, pipe, comma, and field access (`Lean.Json`) -/

private def sampleObj : Lean.Json :=
  jObj [("a", jObj [("x", jNum 10)]), ("b", jObj [("x", jNum 20)])]

-- Comma binds tighter than pipe: `.a, .b | .x` yields `[10, 20]`.
#guard runOkLean ".a, .b | .x" sampleObj == some [jNum 10, jNum 20]

-- Missing field and null propagation yield `null`.
#guard runOkLean ".missing, (null | .a)" sampleObj == some [.null, .null]

-- Quoted field access `."a-b"`.
#guard runOkLean ".\"a-b\"" (jObj [("a-b", .str "ok")]) == some [.str "ok"]

/-! ## Indexing, slicing, and iterators (`Lean.Json`) -/

private def arr102030 : Lean.Json := jArr [jNum 10, jNum 20, jNum 30]

#guard runOkLean "[.[0], .[-1], .[5], .[1:3], .[-2:], .[:2]]" arr102030 ==
  some [jArr [jNum 10, jNum 30, .null, jArr [jNum 20, jNum 30],
              jArr [jNum 20, jNum 30], jArr [jNum 10, jNum 20]]]

-- Fractional indexing truncates toward zero; slicing floors start and ceils end.
#guard runOkLean "[.[-1.9], .[-0.5], .[0.5:2.1]]" arr102030 ==
  some [jArr [jNum 30, jNum 10, arr102030]]

-- String slicing.
#guard runOkLean "[.[1:4], .[-2:], .[:3]]" (.str "abcdef") ==
  some [jArr [.str "bcd", .str "ef", .str "abc"]]

-- Iterator `.[]` and optional `.[]?`.
#guard runOkLean "[.[]]" (jObj [("a", jNum 1), ("b", jNum 2)]) ==
  some [jArr [jNum 1, jNum 2]]

#guard runOkLean ".[]?" .null == some []

/-! ## Array and object constructors (`Lean.Json`) -/

-- Shorthand `{a, "b"}` and computed key `{("k" + "3"): (.a + .b)}`.
#guard runOkLean "{a, \"b\", (\"k\" + \"3\"): (.a + .b)}"
  (jObj [("a", jNum 1), ("b", jNum 2)]) ==
  some [jObj [("a", jNum 1), ("b", jNum 2), ("k3", jNum 3)]]

-- Cartesian product ordering in object construction: rightmost key varies fastest.
#guard runOkLean "{a: (1, 2), b: (3, 4)}" .null ==
  some [ jObj [("a", jNum 1), ("b", jNum 3)],
         jObj [("a", jNum 1), ("b", jNum 4)],
         jObj [("a", jNum 2), ("b", jNum 3)],
         jObj [("a", jNum 2), ("b", jNum 4)] ]

-- Duplicate keys in object construction use last-wins.
#guard runOkLean "{a: 1, a: 2}" .null == some [jObj [("a", jNum 2)]]

/-! ## Ordered outputs before error, `?`, and `try ... catch ...` -/

-- `(1, error("boom"))` preserves `1` before the runtime error.
#guard
  match run "1, error(\"boom\")" (.null : Lean.Json) with
  | .ok { outputs := xs, error? := some (.userError "boom") } => xs == [jNum 1]
  | _ => false

-- `[(1, error("boom"))?]` keeps outputs emitted before the suppressed error.
#guard runOkLean "[(1, error(\"boom\"))?]" .null == some [jArr [jNum 1]]

-- `try ... catch ...` feeds the error message string to the catch handler.
#guard runOkLean "[try (1, error(\"boom\")) catch .]" .null ==
  some [jArr [jNum 1, .str "boom"]]

/-! ## Selection, control flow, defined-or, boolean ops, and comparisons -/

#guard runOkLean "[.[] | select(. > 2)]" (jArr [jNum 1, jNum 2, jNum 3, jNum 4, jNum 5]) ==
  some [jArr [jNum 3, jNum 4, jNum 5]]

#guard runOkLean "[(null, false) // 42, (false, 1, null, 2) // 42]" .null ==
  some [jArr [jNum 42, jNum 1, jNum 2]]

#guard runOkLean "if . > 5 then \"big\" elif . > 0 then \"pos\" else \"neg\" end" (jNum 1) ==
  some [.str "pos"]

-- `if` without `else` defaults to `.`.
#guard runOkLean "if false then 0 end" (jNum 42) == some [jNum 42]

-- Short-circuiting `and` / `or`.
#guard runOkLean "[false and error(\"no\"), true or error(\"no\")]" .null ==
  some [jArr [.bool false, .bool true]]

-- `jq` total type order: `null < false < true < number < string < array < object`.
#guard runOkLean "[null < false, false < true, true < 0, 0 < \"\", \"\" < [], [] < {}]" .null ==
  some [jArr [.bool true, .bool true, .bool true, .bool true, .bool true, .bool true]]

/-! ## Arithmetic, core builtins, and `$var` environment -/

#guard runOkLean "map(. * 10)" (jArr [jNum 1, jNum 2, jNum 3]) ==
  some [jArr [jNum 10, jNum 20, jNum 30]]

#guard runOkLean "[. - [2], reverse, first, last, length]"
  (jArr [jNum 1, jNum 2, jNum 3, jNum 2]) ==
  some [jArr [jArr [jNum 1, jNum 3], jArr [jNum 2, jNum 3, jNum 2, jNum 1],
              jNum 1, jNum 2, jNum 4]]

#guard runOkLean "\"hi \" + $who" .null { bindings := [("who", .str "world")] } ==
  some [.str "hi world"]

-- Unbound variable produces `EvalError.unboundVar`.
#guard
  match run "$missing" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.unboundVar "missing") } => true
  | _ => false

/-! ## Lexical binding and destructuring (`as`, `[...]`, `{...}`, `?//`) -/

-- Cross-checked against pinned `jq-1.8.1` (`jq-linux-amd64`).
#guard runOkLean ". as $x | $x + 1" (jNum 5) == some [jNum 6]

-- `as` preserves `.` in its body.
#guard runOkLean ".a as $x | .b + $x" (jObj [("a", jNum 10), ("b", jNum 20)]) == some [jNum 30]

-- Multi-value generator on LHS of `as` runs body once per output.
#guard runOkLean "(10, 20) as $x | . + $x" (jNum 1) == some [jNum 11, jNum 21]

-- Lexical shadowing: inner `$x` shadows outer `$x`.
#guard runOkLean ". as $x | ($x + 1) as $x | $x" (jNum 1) == some [jNum 2]

-- Body of `as` is a full `Query` (including `,`).
#guard runOkLean ". as $x | $x + 1, $x + 2" (jNum 1) == some [jNum 2, jNum 3]

-- Array destructuring (including missing trailing elements -> `null`).
#guard runOkLean ". as [$a, $b] | [$a, $b]" (jArr [jNum 1, jNum 2, jNum 3]) ==
  some [jArr [jNum 1, jNum 2]]
#guard runOkLean ". as [$a, $b] | [$a, $b]" (jArr [jNum 1]) == some [jArr [jNum 1, .null]]

-- Nested object/array destructuring, shorthand `{$a, $b}`, `{$a: pat}`, and computed key.
#guard runOkLean ". as {a: $x, b: [$y, $z]} | [$x, $y, $z]"
  (jObj [("a", jNum 1), ("b", jArr [jNum 2, jNum 3])]) ==
  some [jArr [jNum 1, jNum 2, jNum 3]]
#guard runOkLean ". as {$a, $b} | $a + $b" (jObj [("a", jNum 1), ("b", jNum 2)]) == some [jNum 3]
#guard runOkLean ". as {$a: {x: $v}} | [$a, $v]"
  (jObj [("a", jObj [("x", jNum 1)])]) ==
  some [jArr [jObj [("x", jNum 1)], jNum 1]]
#guard runOkLean ". as {(.k): $v} | $v"
  (jObj [("k", .str "a"), ("a", jNum 99)]) == some [jNum 99]

-- Alternative destructuring (`?//`): matching branch binds its vars; unbound branch vars default to `null`.
#guard runOkLean ". as {a: $x} ?// [$x, $y] | [$x, $y]" (jArr [jNum 1, jNum 2]) ==
  some [jArr [jNum 1, jNum 2]]
#guard runOkLean ". as {a: $x} ?// [$x, $y] | [$x, $y]" (jObj [("a", jNum 9)]) ==
  some [jArr [jNum 9, .null]]

-- Alternative destructuring: when all branches fail, yields the last branch's runtime error.
#guard
  match run ". as {a: $x} ?// [$x, $y] | [$x, $y]" (jNum 42) with
  | .ok { outputs := [], error? := some (.typeError _) } => true
  | _ => false

-- Null destructuring yields `null` for bound variables.
#guard runOkLean ". as [$a, $b] | [$a, $b]" .null == some [jArr [.null, .null]]
#guard runOkLean ". as {a: $x} | $x" .null == some [.null]

/-! ## Stateful stream folds (`reduce` and `foreach`) -/

-- Cross-checked against pinned `jq-1.8.1` (`jq-linux-amd64`).
#guard runOkLean "reduce .[] as $x (0; . + $x)" (jArr [jNum 1, jNum 2, jNum 3, jNum 4]) ==
  some [jNum 10]
#guard runOkLean "reduce .[] as $x (0; . + $x)" (jArr []) == some [jNum 0]
#guard runOkLean "reduce .[] as [$a, $b] (0; . + $a * $b)"
  (jArr [jArr [jNum 1, jNum 2], jArr [jNum 3, jNum 4]]) == some [jNum 14]
#guard runOkLean "reduce .xs[] as $x (.k; . + $x)"
  (jObj [("k", jNum 10), ("xs", jArr [jNum 1, jNum 2])]) == some [jNum 13]

-- Multi-output update in `reduce` keeps the last output; `empty` update resets accumulator to `null`.
#guard runOkLean "reduce .[] as $x (0; ., . + $x)" (jArr [jNum 1, jNum 2]) == some [jNum 3]
#guard runOkLean "reduce .[] as $x (0; empty)" (jArr [jNum 1, jNum 2]) == some [.null]
#guard runOkLean "reduce .[] as $x (10; if $x == 2 then empty else . + $x end)"
  (jArr [jNum 1, jNum 2, jNum 3]) == some [jNum 3]

-- `foreach` 2-arg (default extract `.`) and 3-arg (explicit extract with `$x` in scope).
#guard runOkLean "[foreach .[] as $x (0; . + $x)]" (jArr [jNum 1, jNum 2, jNum 3]) ==
  some [jArr [jNum 1, jNum 3, jNum 6]]
#guard runOkLean "[foreach .[] as $x (0; . + $x; [., $x])]" (jArr [jNum 1, jNum 2, jNum 3]) ==
  some [jArr [jArr [jNum 1, jNum 1], jArr [jNum 3, jNum 2], jArr [jNum 6, jNum 3]]]
#guard runOkLean "[foreach .[] as $x (0; . + $x; .)]" (jArr []) == some [jArr []]

-- Multi-output update/extract and `empty` update reset in `foreach`.
#guard runOkLean "[foreach .[] as $x (0; ., . + $x; .)]" (jArr [jNum 1, jNum 2]) ==
  some [jArr [jNum 0, jNum 1, jNum 1, jNum 3]]
#guard runOkLean "[foreach .[] as $x (0; . + $x; ., . * 10)]" (jArr [jNum 1, jNum 2]) ==
  some [jArr [jNum 1, jNum 10, jNum 3, jNum 30]]
#guard runOkLean "[foreach .[] as $x (10; if $x == 2 then empty else . + $x end; .)]"
  (jArr [jNum 1, jNum 2, jNum 3]) == some [jArr [jNum 11, jNum 3]]

/-! ## Scoped user-defined filters (`def`, bounded call-depth fuel) -/

-- Cross-checked against pinned `jq-1.8.1` (`jq-linux-amd64`).
#guard runOkLean "def inc: . + 1; inc" (jNum 5) == some [jNum 6]
#guard runOkLean "def addn($n): . + $n; addn(3)" (jNum 5) == some [jNum 8]
#guard runOkLean "def apply(f): f | f; apply(. + 1)" (jNum 5) == some [jNum 7]
#guard runOkLean "def add2(f; g): f + g; add2(. + 1; . * 2)" (jNum 5) == some [jNum 16]
#guard runOkLean "def pair(a; b): a, b; pair(10; 20)" (jNum 1) == some [jNum 10, jNum 20]

-- Arity overloading, lexical closures, shadowing, and call-by-value generator params.
#guard runOkLean "def f: 1; def f($x): $x + 10; [f, f(2)]" (jNum 5) ==
  some [jArr [jNum 1, jNum 12]]
#guard runOkLean "def outer: 10; def inner: outer + 1; inner" (jNum 1) == some [jNum 11]
#guard runOkLean ". as $k | def addk: . + $k; 5 | addk" (jNum 10) == some [jNum 15]
#guard runOkLean "def shadow: 1; (def shadow: 2; shadow), shadow" (jNum 1) ==
  some [jNum 2, jNum 1]
#guard runOkLean "def twice($x): $x + $x; twice(10, 20)" (jNum 1) == some [jNum 20, jNum 40]

-- Bounded recursion within `defaultCallFuel` (64): factorial of 5 = 120.
#guard runOkLean "def fact: if . <= 1 then 1 else . * ((. - 1) | fact) end; fact" (jNum 5) ==
  some [jNum 120]

-- Explicit bounded-fuel limit: unbounded recursion terminates with `EvalError.callDepthExceeded`.
#guard
  match run "def loop: loop; loop" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.callDepthExceeded "loop" 0) } => true
  | _ => false

/-! ## Path tracking and update/assignment (`path`, `getpath`, `setpath`, `del`, `|=`, `=`, ...) -/

-- Cross-checked against pinned `jq-1.8.1` (`jq-linux-amd64`).
#guard runOkLean "path(.a.b[1])" (jObj [("a", jObj [("b", jArr [jNum 10, jNum 20])])]) ==
  some [jArr [.str "a", .str "b", jNum 1]]
#guard runOkLean "path(.[-1])" (jArr [jNum 10, jNum 20, jNum 30]) == some [jArr [jNum (-1)]]
#guard runOkLean "[path(.[] | select(. > 1))]" (jArr [jNum 1, jNum 2, jNum 3]) ==
  some [jArr [jArr [jNum 1], jArr [jNum 2]]]
#guard runOkLean "getpath([\"a\", 1])" (jObj [("a", jArr [jNum 10, jNum 20])]) == some [jNum 20]
#guard runOkLean "getpath([-1])" (jArr [jNum 10, jNum 20, jNum 30]) == some [jNum 30]

-- `setpath` auto-vivification, null-padding, and negative index update.
#guard runOkLean "setpath([\"a\", \"b\"]; 42)" (jObj []) ==
  some [jObj [("a", jObj [("b", jNum 42)])]]
#guard runOkLean "setpath([\"a\", 0]; 7)" .null == some [jObj [("a", jArr [jNum 7])]]
#guard runOkLean "setpath([2]; 9)" (jArr []) == some [jArr [.null, .null, jNum 9]]
#guard runOkLean "setpath([-1]; 99)" (jArr [jNum 10, jNum 20, jNum 30]) ==
  some [jArr [jNum 10, jNum 20, jNum 99]]

-- `del` and `delpaths` (including reverse-order multi-index deletion).
#guard runOkLean "del(.a)" (jObj [("a", jNum 1), ("b", jNum 2)]) == some [jObj [("b", jNum 2)]]
#guard runOkLean "del(.[0], .[2])" (jArr [jNum 10, jNum 20, jNum 30]) == some [jArr [jNum 20]]
#guard runOkLean "del(.[-1])" (jArr [jNum 10, jNum 20, jNum 30]) == some [jArr [jNum 10, jNum 20]]
#guard runOkLean "delpaths([[\"a\", 0]])" (jObj [("a", jArr [jNum 1, jNum 2])]) ==
  some [jObj [("a", jArr [jNum 2])]]

-- Update operator `|=` (including `|= empty` deletion and filtered paths).
#guard runOkLean ".a |= . + 1" (jObj [("a", jNum 1)]) == some [jObj [("a", jNum 2)]]
#guard runOkLean "(.a, .b) |= . + 10" (jObj [("a", jNum 1), ("b", jNum 2)]) ==
  some [jObj [("a", jNum 11), ("b", jNum 12)]]
#guard runOkLean "(.[] | select(. > 1)) |= . * 10" (jArr [jNum 1, jNum 2, jNum 3]) ==
  some [jArr [jNum 1, jNum 20, jNum 30]]
#guard runOkLean ".[-1] |= . + 1" (jArr [jNum 10, jNum 20, jNum 30]) ==
  some [jArr [jNum 10, jNum 20, jNum 31]]
#guard runOkLean ".a |= empty" (jObj [("a", jNum 1), ("b", jNum 2)]) == some [jObj [("b", jNum 2)]]
#guard runOkLean ".[1] |= empty" (jArr [jNum 10, jNum 20, jNum 30]) == some [jArr [jNum 10, jNum 30]]
#guard runOkLean ".[] |= (if . == 2 then empty else . * 10 end)" (jArr [jNum 1, jNum 2, jNum 3]) ==
  some [jArr [jNum 10, jNum 30]]

-- Plain assignment `=` and compound updates `+=`, `-=`, `*=`, `//=` (RHS evaluated on original root).
#guard runOkLean ".a = .b" (jObj [("a", jNum 1), ("b", jNum 2)]) ==
  some [jObj [("a", jNum 2), ("b", jNum 2)]]
#guard runOkLean "[.a = (1, 2)]" (jObj [("a", jNum 0)]) ==
  some [jArr [jObj [("a", jNum 1)], jObj [("a", jNum 2)]]]
#guard runOkLean ".a += .b" (jObj [("a", jNum 1), ("b", jNum 10)]) ==
  some [jObj [("a", jNum 11), ("b", jNum 10)]]
#guard runOkLean ".a //= .b" (jObj [("a", .null), ("b", jNum 5)]) ==
  some [jObj [("a", jNum 5), ("b", jNum 5)]]
#guard runOkLean ".a //= .b" (jObj [("a", jNum 1), ("b", jNum 5)]) ==
  some [jObj [("a", jNum 1), ("b", jNum 5)]]

-- Invalid path expression returns a runtime type error.
#guard
  match run "path(1)" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.typeError _) } => true
  | _ => false

/-! ## Recursive descent (`..`, `recurse`, `recurse(f)`, `recurse(f; cond)`) -/

-- Cross-checked against pinned `jq-1.8.1` (`jq-linux-amd64`).
#guard runOkLean "[.. | select(type == \"number\")]"
  (jObj [("a", jArr [jNum 1, jObj [("b", jNum 2)]])]) ==
  some [jArr [jNum 1, jNum 2]]
#guard runOkLean "[..]" (jObj [("a", jArr [jNum 1, jNum 2])]) ==
  some [jArr [jObj [("a", jArr [jNum 1, jNum 2])], jArr [jNum 1, jNum 2], jNum 1, jNum 2]]
#guard runOkLean "[recurse]" (jObj [("a", jNum 1)]) == some [jArr [jObj [("a", jNum 1)], jNum 1]]
#guard runOkLean "[..]" (jNum 42) == some [jArr [jNum 42]]

-- Path tracking integration: `path(..)`, `(.. | select(...)) |= ...`, `del(.. | select(...))`.
#guard runOkLean "[path(..)]" (jObj [("a", jArr [jNum 1, jNum 2])]) ==
  some [jArr [jArr [], jArr [.str "a"], jArr [.str "a", jNum 0], jArr [.str "a", jNum 1]]]
#guard runOkLean "[path(..)]" (jNum 42) == some [jArr [jArr []]]
#guard runOkLean "(.. | select(type == \"number\")) |= . * 10"
  (jObj [("a", jArr [jNum 1, jObj [("b", jNum 2)]])]) ==
  some [jObj [("a", jArr [jNum 10, jObj [("b", jNum 20)]])]]
#guard runOkLean "del(.. | select(. == null))"
  (jObj [("a", jNum 1), ("b", .null), ("c", jObj [("d", .null), ("e", jNum 2)])]) ==
  some [jObj [("a", jNum 1), ("c", jObj [("e", jNum 2)])]]

-- `recurse(f)` and `recurse(f; cond)` (bounded by `defaultCallFuel := 64`).
#guard runOkLean "[recurse(.a? // .b? | select(. != null))]"
  (jObj [("a", jObj [("b", jNum 1)])]) ==
  some [jArr [jObj [("a", jObj [("b", jNum 1)])], jObj [("b", jNum 1)], jNum 1]]
#guard runOkLean "[recurse(. + 1; . <= 4)]" (jNum 1) ==
  some [jArr [jNum 1, jNum 2, jNum 3, jNum 4]]
#guard runOkLean "[recurse(. + 1; . <= 4)]" (jNum 5) == some [jArr [jNum 5]]

-- Explicit bounded-fuel limit on non-terminating `recurse(. + 1)`.
#guard
  match run "recurse(. + 1)" (jNum 0) with
  | .ok { outputs := _, error? := some (.callDepthExceeded "recurse" 1) } => true
  | _ => false

/-! ## String interpolation (`\(...)`) and `@format` filters -/

-- Cross-checked against pinned `jq-1.8.1` (`jq-linux-amd64`).
#guard runOkLean "\"x=\\(.a)\"" (jObj [("a", jNum 7)]) == some [.str "x=7"]
#guard runOkLean "\"a=\\(.a), b=\\(.b)\""
  (jObj [("a", .str "hi"), ("b", jArr [jNum 1, jNum 2])]) == some [.str "a=hi, b=[1,2]"]
#guard runOkLean "[\"x=\\(1, 2)\"]" .null == some [jArr [.str "x=1", .str "x=2"]]
#guard runOkLean "\"a=\\(\"b=\\(.x)\")\"" (jObj [("x", jNum 1)]) == some [.str "a=b=1"]
#guard runOkLean "\"x=\\((1 + 2) * 3)\"" .null == some [.str "x=9"]

-- Format filters `@text`, `@json`, `@base64`, `@base64d`, `@uri`, `@urid`, `@html`, `@csv`, `@tsv`, `@sh`.
#guard runOkLean "@text" (jNum 42) == some [.str "42"]
#guard runOkLean "@text" (.str "hi") == some [.str "hi"]
#guard runOkLean "@json" (jObj [("a", jNum 1)]) == some [.str "{\"a\":1}"]
#guard runOkLean "@base64" (.str "hi") == some [.str "aGk="]
#guard runOkLean "@base64d" (.str "aGk=") == some [.str "hi"]
#guard runOkLean "@uri" (.str "hello world & 100%") == some [.str "hello%20world%20%26%20100%25"]
#guard runOkLean "@urid" (.str "hello%20world") == some [.str "hello world"]
#guard runOkLean "@html" (.str "<a href=\"x\">&'</a>") ==
  some [.str "&lt;a href=&quot;x&quot;&gt;&amp;&apos;&lt;/a&gt;"]
#guard runOkLean "@csv" (jArr [jNum 1, .str "a,b", .str "c\"d", .null, .bool true]) ==
  some [.str "1,\"a,b\",\"c\"\"d\",,true"]
#guard runOkLean "@tsv" (jArr [jNum 1, .str "a\tb\nc\\d", .null]) ==
  some [.str "1\ta\\tb\\nc\\\\d\t"]
#guard runOkLean "@sh" (.str "it's ok") == some [.str "'it'\\''s ok'"]
#guard runOkLean "@sh" (jArr [jNum 1, .str "a b", .str "it's"]) ==
  some [.str "1 'a b' 'it'\\''s'"]

-- Format-prefixed interpolated strings and plain format-prefixed strings.
#guard runOkLean "@uri \"https://example.com/?q=\\(.q)\"" (jObj [("q", .str "a b&c")]) ==
  some [.str "https://example.com/?q=a%20b%26c"]
#guard runOkLean "@json \"v=\\(.x)\"" (jObj [("x", .str "a\"b")]) ==
  some [.str "v=\"a\\\"b\""]
#guard runOkLean "@uri \"a b\"" .null == some [.str "a b"]

-- Unknown format returns a runtime type error.
#guard
  match run "@unknown" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.typeError "unknown is not a valid format") } => true
  | _ => false

/-! ## Division (`/`), modulo (`%`), string splitting, and `/=`, `%=` assignments -/

-- Cross-checked against pinned `jq-1.8.1` (`jq-linux-amd64`).
#guard runOkLean "[10 / 4, 10 / 2, 1 / 8, -7 / 2, 0 / 5]" .null ==
  some [jArr [ .num ⟨25, 1⟩, jNum 5, .num ⟨125, 3⟩, .num ⟨-35, 1⟩, jNum 0 ]]

-- Non-terminating decimal division truncates at `defaultDivPrecision` (16) fractional digits (NOT binary64).
#guard runOkLean "1 / 3" .null == some [.num ⟨3333333333333333, 16⟩]

-- Division by zero returns a runtime type error.
#guard
  match run "1 / 0" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.typeError _) } => true
  | _ => false

-- Truncated integer modulo (`%`) matches `jq` 1.8.1 sign and truncation semantics.
#guard runOkLean "[10 % 3, -10 % 3, 10 % -3, -10 % -3, 5.9 % 2.1]" .null ==
  some [jArr [jNum 1, jNum (-1), jNum 1, jNum (-1), jNum 1]]

-- Modulo by zero returns a runtime type error.
#guard
  match run "10 % 0" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.typeError _) } => true
  | _ => false

-- String splitting via `/`.
#guard runOkLean "[\"a,b,c\" / \",\", \"abc\" / \"\", \"\" / \",\", \"a--b--c\" / \"--\"]" .null ==
  some [jArr [ jArr [.str "a", .str "b", .str "c"],
               jArr [.str "a", .str "b", .str "c"],
               jArr [],
               jArr [.str "a", .str "b", .str "c"] ]]

-- `/=` and `%=` update assignments.
#guard runOkLean ".a /= 4" (jObj [("a", jNum 10)]) == some [jObj [("a", .num ⟨25, 1⟩)]]
#guard runOkLean ".a %= 3" (jObj [("a", jNum 10)]) == some [jObj [("a", jNum 1)]]
#guard runOkLean ".a /= \",\"" (jObj [("a", .str "x,y")]) ==
  some [jObj [("a", jArr [.str "x", .str "y"])]]

/-! ## Non-local labeled break (`label $x | body`, `break $x`) -/

-- Cross-checked against pinned `jq-1.8.1` (`jq-linux-amd64`).
#guard runOkLean "[label $out | (1, 2, break $out, 3)]" .null == some [jArr [jNum 1, jNum 2]]
#guard runOkLean
  "[label $out | foreach [1,2,3,4][] as $x (0; . + $x; if . > 4 then break $out else . end)]"
  .null == some [jArr [jNum 1, jNum 3]]
#guard runOkLean "[label $a | label $b | (1, (2, break $b, 3), 4, break $a, 5)]" .null ==
  some [jArr [jNum 1, jNum 2]]
#guard runOkLean "[label $a | (1, (label $b | (2, break $a, 3)), 4)]" .null ==
  some [jArr [jNum 1, jNum 2]]
#guard runOkLean "[label $out | try (1, break $out, 2) catch \"caught\"]" .null ==
  some [jArr [jNum 1, .str "caught"]]
#guard runOkLean "[label $out | (1, break $out, 2)?]" .null == some [jArr [jNum 1]]
#guard runOkLean
  "label $out | reduce [1,2,3,4][] as $x (0; if $x == 3 then break $out else . + $x end)"
  .null == some []

-- Unbound `break $missing` outside a matching `label` yields `EvalError.breakLabel` (runtime divergence from jq compile error).
#guard
  match run "break $missing" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.breakLabel "missing") } => true
  | _ => false

/-! ## Typed slice paths (`{"start": ..., "end": ...}` in `path`, `getpath`, `setpath`, `del`, `=`, `|=`) -/

private def arr4 : Lean.Json := jArr [jNum 10, jNum 20, jNum 30, jNum 40]

-- Cross-checked against pinned `jq-1.8.1` (`jq-linux-amd64`).
#guard runOkLean "path(.[1:3])" arr4 ==
  some [jArr [jObj [("start", jNum 1), ("end", jNum 3)]]]
#guard runOkLean "path(.[1:])" arr4 ==
  some [jArr [jObj [("start", jNum 1), ("end", .null)]]]
#guard runOkLean "path(.[:2])" arr4 ==
  some [jArr [jObj [("start", .null), ("end", jNum 2)]]]
#guard runOkLean "path(.[-2:])" arr4 ==
  some [jArr [jObj [("start", jNum (-2)), ("end", .null)]]]
#guard runOkLean "path(.[0.5:2.1])" arr4 ==
  some [jArr [jObj [("start", .num ⟨5, 1⟩), ("end", .num ⟨21, 1⟩)]]]
#guard runOkLean "path(.[1:4])" (.str "abcdef") ==
  some [jArr [jObj [("start", jNum 1), ("end", jNum 4)]]]
#guard runOkLean "path(.[1:3])" .null ==
  some [jArr [jObj [("start", jNum 1), ("end", jNum 3)]]]
#guard runOkLean "[path(.[(0,1):3])]" arr4 ==
  some [jArr [ jArr [jObj [("start", jNum 0), ("end", jNum 3)]],
               jArr [jObj [("start", jNum 1), ("end", jNum 3)]] ]]

-- `getpath` with slice paths (both `"start"` and `"end"` keys required, matching `jq` 1.8.1).
#guard runOkLean "getpath([{\"start\":1,\"end\":3}])" arr4 == some [jArr [jNum 20, jNum 30]]
#guard runOkLean "getpath([{\"start\":1,\"end\":null}])" arr4 ==
  some [jArr [jNum 20, jNum 30, jNum 40]]
#guard runOkLean "getpath([{\"start\":null,\"end\":2}])" arr4 == some [jArr [jNum 10, jNum 20]]
#guard runOkLean "getpath([{\"start\":0.5,\"end\":2.1}])" arr4 ==
  some [jArr [jNum 10, jNum 20, jNum 30]]
#guard runOkLean "getpath([{\"start\":1,\"end\":4}])" (.str "abcdef") == some [.str "bcd"]
#guard
  match run "getpath([{\"start\":1}])" arr4 with
  | .ok { outputs := [], error? := some (.typeError _) } => true
  | _ => false
#guard
  match run "getpath([{}])" arr4 with
  | .ok { outputs := [], error? := some (.typeError _) } => true
  | _ => false

-- `setpath`, `=`, `|=`, and `del` on array slices (shrink, grow, reverse, empty deletion, nested).
#guard runOkLean "setpath([{\"start\":1,\"end\":3}]; [99])" arr4 ==
  some [jArr [jNum 10, jNum 99, jNum 40]]
#guard runOkLean "setpath([{\"start\":1,\"end\":3}]; [8,9,10])" arr4 ==
  some [jArr [jNum 10, jNum 8, jNum 9, jNum 10, jNum 40]]
#guard runOkLean "setpath([{\"start\":1,\"end\":3}]; [9])" .null == some [jArr [jNum 9]]
#guard runOkLean ".[1:3] = [99]" arr4 == some [jArr [jNum 10, jNum 99, jNum 40]]
#guard runOkLean ".[1:3] |= reverse" arr4 == some [jArr [jNum 10, jNum 30, jNum 20, jNum 40]]
#guard runOkLean ".[1:3] |= empty" arr4 == some [jArr [jNum 10, jNum 40]]
#guard runOkLean "del(.[1:3])" arr4 == some [jArr [jNum 10, jNum 40]]
#guard runOkLean "del(.[0:1], .[2:4])" arr4 == some [jArr [jNum 20]]
#guard runOkLean ".[-2:] = [7]" arr4 == some [jArr [jNum 10, jNum 20, jNum 7]]
#guard runOkLean ".[1:3][0] = 99" arr4 == some [jArr [jNum 10, jNum 99, jNum 30, jNum 40]]
#guard runOkLean "del(.[1:3][0])" arr4 == some [jArr [jNum 10, jNum 30, jNum 40]]

-- Error cases matching `jq` 1.8.1: string slice updates/deletes and non-array slice assignment.
#guard
  match run ".[1:3] = \"XY\"" (Lean.Json.str "abcdef") with
  | .ok { outputs := [], error? := some (.typeError "Cannot update string slices") } => true
  | _ => false
#guard
  match run "del(.[1:3])" (Lean.Json.str "abcdef") with
  | .ok { outputs := [], error? := some (.typeError "Cannot delete fields from string") } => true
  | _ => false
#guard
  match run ".[1:3] = 99" arr4 with
  | .ok { outputs := [], error? := some (.typeError "A slice of an array can only be assigned another array") } => true
  | _ => false

/-! ## Carrier agreement and key-order fidelity on `Silmaril.Formats.Json.Tree.Rfc` -/

private def rfcObj : Silmaril.Formats.Json.Tree.Rfc :=
  JsonCarrier.mkObject
    [ ("b", JsonCarrier.mkNumber (Num.ofNat 1)),
      ("a", JsonCarrier.mkNumber (Num.ofNat 2)) ]

-- `Json.Tree.Rfc` preserves insertion order for `keys_unsorted`, while `keys` sorts.
#guard
  match run "[keys, keys_unsorted, length, has(\"a\"), has(\"c\"), type]" rfcObj with
  | .ok { outputs := [out], error? := none } =>
    eqVal out
      (JsonCarrier.mkArray
        [ JsonCarrier.mkArray [JsonCarrier.mkString "a", JsonCarrier.mkString "b"],
          JsonCarrier.mkArray [JsonCarrier.mkString "b", JsonCarrier.mkString "a"],
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkBool true,
          JsonCarrier.mkBool false,
          JsonCarrier.mkString "object" ])
  | _ => false

end Silmaril.Formats.Jq.Examples
