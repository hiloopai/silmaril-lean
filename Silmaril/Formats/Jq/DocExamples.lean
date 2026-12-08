module

import Silmaril.Formats.Jq.Thms
import Silmaril.Formats.Jq.Tactic
import Silmaril.Formats.Jq.Stream
meta import Silmaril.Formats.Jq.Defs
meta import Silmaril.Formats.Jq.Stream

/-! # Runnable examples for `docs/formats/json/jq-query.md`

Checked under `lake build --wfail +Silmaril.Formats.Jq.DocExamples`.
-/

namespace Silmaril.Formats.Jq.DocExamples

open Silmaril.Formats.Jq

private def jNum (n : Int) : Lean.Json := Lean.Json.num (Lean.JsonNumber.fromInt n)
private def jArr (xs : List Lean.Json) : Lean.Json := Lean.Json.arr xs.toArray
private def jObj (kvs : List (String × Lean.Json)) : Lean.Json := Lean.Json.mkObj kvs

/-! ## 1. `parse` / `compile` / `eval` / `run` pipeline (`Lean.Json`) -/

private def sample : Lean.Json :=
  jObj [("items", jArr [jNum 1, jNum 2, jNum 3, jNum 4])]

#guard match compile ".items[] | select(. > 2)" with
  | .ok prog => runCompiled prog sample == Outcome.ok [jNum 3, jNum 4]
  | .error _ => false

#guard match run ".items | map(. * 10)" sample with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 20, jNum 30, jNum 40]]
  | .error _ => false

-- External `$var` bindings via `Env`:
#guard match run "\"hi \" + $who" (.null : Lean.Json) { bindings := [("who", .str "silmaril")] } with
  | .ok out => out == Outcome.ok [.str "hi silmaril"]
  | .error _ => false

/-! ## 2. Ordered results and error preservation (`Outcome`, `?`, `try ... catch`) -/

-- Outputs emitted before a runtime error are preserved alongside `error?`.
#guard match run "1, error(\"boom\"), 2" (.null : Lean.Json) with
  | .ok { outputs := xs, error? := some (.userError "boom") } => xs == [jNum 1]
  | _ => false

-- `?` suppresses the error while keeping prior outputs; `try ... catch` handles the error message.
#guard match run "[try (1, error(\"boom\")) catch .]" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jArr [jNum 1, .str "boom"]]
  | .error _ => false

/-! ## 3. Direct AST constructors (`Expr`) -/

private def gtTwo : Expr :=
  .pipe (.iter .identity false)
    (.select (.binOp .gt .identity (.lit (.number (Num.ofNat 2)))))

#guard eval Env.empty gtTwo (jArr [jNum 1, jNum 3, jNum 2, jNum 5]) ==
  Outcome.ok [jNum 3, jNum 5]

/-! ## 4. `Silmaril.Formats.Json.Tree.Rfc` carrier (insertion-order `keys_unsorted`) -/

private def rfcDoc : Silmaril.Formats.Json.Tree.Rfc :=
  JsonCarrier.mkObject
    [ ("b", JsonCarrier.mkNumber (Num.ofNat 1)),
      ("a", JsonCarrier.mkNumber (Num.ofNat 2)) ]

#guard match run "[keys, keys_unsorted]" rfcDoc with
  | .ok { outputs := [out], error? := none } =>
    eqVal out
      (JsonCarrier.mkArray
        [ JsonCarrier.mkArray [JsonCarrier.mkString "a", JsonCarrier.mkString "b"],
          JsonCarrier.mkArray [JsonCarrier.mkString "b", JsonCarrier.mkString "a"] ])
  | _ => false

/-! ## 5. Exact decimal policy (`Num`) and explicit unsupported-syntax rejection -/

-- Exact finite decimal arithmetic (no IEEE-754 float64 rounding error on `0.1 + 0.2 == 0.3`).
#guard match run "0.1 + 0.2 == 0.3" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [.bool true]
  | .error _ => false

-- Unsupported `jq` 1.8.1 constructs fail explicitly with `ParseError.unsupported`.
#guard match parse "include \"m\"; ." with
  | .error (.unsupported "include directive") => true
  | _ => false
#guard match parse "$__loc__" with
  | .error (.unsupported "$__loc__") => true
  | _ => false
#guard match parse "module {}; ." with
  | .error (.unsupported "module directive") => true
  | _ => false
#guard match parse "import \"m\" as m; ." with
  | .error (.unsupported "import directive") => true
  | _ => false

/-! ## 6. Scoped `jq"..."`, `jq_cert"..."`, `jq_eval`, cache reuse, and `@[jq_eval]` hooks -/

section MacrosAndTactic

open scoped Silmaril.Formats.Jq.Syntax

-- Compile-time `jq"..."` elaborates to `Expr` (default) or `Compiled` (when expected).
private def compiledPipe : Compiled := jq".a, .b | .x"

example : compiledPipe.source = ".a, .b | .x" := rfl

-- `jq_cert"..."` bundles `Compiled` with a kernel-checked `rfl` parse certificate (`ParsedQuery`).
private def certMapAdd : ParsedQuery := jq_cert"map(. + 10)"

private theorem certMapAdd_parse : parse "map(. + 10)" = .ok certMapAdd.compiled.expr :=
  certMapAdd.parse_eq

-- Kernel-checked evaluation via `jq_eval` (standard axioms only).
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

-- Parse-cache reuse: `run_of_parse certMapAdd_parse` turns `run "map(. + 10)"` into `eval` without re-parsing.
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

-- Sub-filter eval-cache reuse via `eval_pipe_cached` + `jq_eval`.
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

-- Opt-in extension via `@[jq_eval]` attribute and local `jq_eval [h1, h2]` lemmas.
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

end MacrosAndTactic

/-! ## 7. Lexical binding (`as`), destructuring (`[...]`, `{...}`, `?//`), `reduce`, and `foreach` -/

section BindingAndFolds

open scoped Silmaril.Formats.Jq.Syntax

-- Generator + lexical binding: `(1, 2) as $x | $x * 10` runs the body for each generated value.
#guard match run "(1, 2) as $x | $x * 10" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jNum 10, jNum 20]
  | .error _ => false

-- Alternative destructuring (`?//`): matching branch binds its vars; unbound branch vars default to `null`.
#guard match run ". as {a: $x} ?// [$x, $y] | [$x, $y]" (jObj [("a", jNum 9)]) with
  | .ok out => out == Outcome.ok [jArr [jNum 9, .null]]
  | .error _ => false

-- Stateful stream folds (`reduce` and `foreach`), kernel-checked via `jq_eval`:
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

end BindingAndFolds

/-! ## 8. Scoped user-defined filters (`def`) and explicit `defaultCallFuel` (64) limit -/

section ScopedDef

open scoped Silmaril.Formats.Jq.Syntax

-- Filter parameter (call-by-name) and bounded recursion within `defaultCallFuel` (64):
#guard match run "def apply(f): f | f; apply(. + 1)" (jNum 5) with
  | .ok out => out == Outcome.ok [jNum 7]
  | .error _ => false

#guard match run "def fact: if . <= 1 then 1 else . * ((. - 1) | fact) end; fact" (jNum 5) with
  | .ok out => out == Outcome.ok [jNum 120]
  | .error _ => false

-- Unbounded recursion terminates explicitly with `EvalError.callDepthExceeded` at `defaultCallFuel` (64):
#guard match run "def loop: loop; loop" (.null : Lean.Json) with
  | .ok { outputs := [], error? := some (.callDepthExceeded "loop" 0) } => true
  | _ => false

-- Kernel-checked `def` with value parameter (`$n`) via `jq_eval`:
example :
    eval Env.empty jq"def addn($n): . + $n; addn(3)"
      (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 5)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 8)) := by
  jq_eval

end ScopedDef

/-! ## 9. Typed `JqPath` API, `path`/`getpath`/`setpath`/`delpaths`/`del`, and updates (`|=`, `=`, `//=`) -/

section PathsAndUpdates

open scoped Silmaril.Formats.Jq.Syntax

-- Typed `JqPath` API directly on `Lean.Json`:
#guard getPath (jObj [("a", jArr [jNum 10, jNum 20])]) [.field "a", .index 1] ==
  Outcome.pure (jNum 20)
#guard setPath (jObj []) [.field "a", .index 0] (jNum 7) ==
  Outcome.pure (jObj [("a", jArr [jNum 7])])
#guard delPaths (jArr [jNum 10, jNum 20, jNum 30]) [[.index 0], [.index 2]] ==
  Outcome.pure (jArr [jNum 20])

-- `path`, `setpath`, `del`:
#guard match run "path(.a[1])" (jObj [("a", jArr [jNum 10, jNum 20])]) with
  | .ok out => out == Outcome.ok [jArr [.str "a", jNum 1]]
  | .error _ => false
#guard match run "setpath([\"a\", 1]; 9)" (.null : Lean.Json) with
  | .ok out => out == Outcome.ok [jObj [("a", jArr [.null, jNum 9])]]
  | .error _ => false
#guard match run "del(.[0], .[2])" (jArr [jNum 10, jNum 20, jNum 30]) with
  | .ok out => out == Outcome.ok [jArr [jNum 20]]
  | .error _ => false

-- `|= empty` deletion and original-root `=` / `//=`:
#guard match run ".[] |= (if . == 2 then empty else . * 10 end)" (jArr [jNum 1, jNum 2, jNum 3]) with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 30]]
  | .error _ => false
#guard match run ".a = .b" (jObj [("a", jNum 1), ("b", jNum 2)]) with
  | .ok out => out == Outcome.ok [jObj [("a", jNum 2), ("b", jNum 2)]]
  | .error _ => false
#guard match run ".a //= .b" (jObj [("a", .null), ("b", jNum 5)]) with
  | .ok out => out == Outcome.ok [jObj [("a", jNum 5), ("b", jNum 5)]]
  | .error _ => false

-- Kernel-checked `.[] |= . + 1` via `jq_eval`:
example :
    eval Env.empty jq".[] |= . + 1"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkNumber (Num.ofNat 3) ]) =
    Outcome.pure (JsonCarrier.mkArray (V := Lean.Json)
      [ JsonCarrier.mkNumber (Num.ofNat 2),
        JsonCarrier.mkNumber (Num.ofNat 3),
        JsonCarrier.mkNumber (Num.ofNat 4) ]) := by
  jq_eval

end PathsAndUpdates

/-! ## 10. Recursive descent (`..`, `recurse`, `recurse(f)`, `recurse(f; cond)`), path tracking, and bounds -/

section RecursiveDescent

open scoped Silmaril.Formats.Jq.Syntax

-- Pre-order DFS descent (`..`) and path tracking (`path(..)`, `|=`, `del`):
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

end RecursiveDescent

/-! ## 11. String interpolation (`\(...)`) and `@format` filters -/

section InterpAndFormats

open scoped Silmaril.Formats.Jq.Syntax

-- Multi-output stream expansion, arbitrary nesting, and `@fmt "..."` prefix:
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

-- Representative `@format` filters:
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

end InterpAndFormats

/-! ## 12. Division (`/`), modulo (`%`), string splitting, and `/=`, `%=` assignments -/

section DivModSplit

open scoped Silmaril.Formats.Jq.Syntax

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

end DivModSplit

/-! ## 13. Non-local labeled break (`label $x | body`, `break $x`) -/

section LabelBreak

open scoped Silmaril.Formats.Jq.Syntax

-- Labelled early termination, `foreach` break, nested scoping, and `try`/`catch`:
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

-- Unbound `break $missing` is reported at runtime as `EvalError.breakLabel`:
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

end LabelBreak

/-! ## 14. Typed slice paths (`PathSeg.slice`), array splice/delete, nested paths, and string errors -/

section SlicePaths

open scoped Silmaril.Formats.Jq.Syntax

private def sliceArr4 : Lean.Json := jArr [jNum 10, jNum 20, jNum 30, jNum 40]

-- Slice path representation (`{"start": ..., "end": ...}` with omitted bounds as `null`):
#guard match run "path(.[1:])" sliceArr4 with
  | .ok out => out == Outcome.ok [jArr [jObj [("start", jNum 1), ("end", .null)]]]
  | .error _ => false

#guard match run "path(.[:2])" sliceArr4 with
  | .ok out => out == Outcome.ok [jArr [jObj [("start", .null), ("end", jNum 2)]]]
  | .error _ => false

-- Array slice splice updates, `|= empty` deletion, multi-slice `del`, and nested slice-then-index:
#guard match run ".[1:3] |= reverse" sliceArr4 with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 30, jNum 20, jNum 40]]
  | .error _ => false

#guard match run ".[1:3] |= empty" sliceArr4 with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 40]]
  | .error _ => false

#guard match run "del(.[0:1], .[2:4])" sliceArr4 with
  | .ok out => out == Outcome.ok [jArr [jNum 20]]
  | .error _ => false

#guard match run ".[1:3][0] = 99" sliceArr4 with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 99, jNum 30, jNum 40]]
  | .error _ => false

#guard match run "del(.[1:3][0])" sliceArr4 with
  | .ok out => out == Outcome.ok [jArr [jNum 10, jNum 30, jNum 40]]
  | .error _ => false

-- String slice read vs. update/delete errors and non-array assignment error:
#guard match run "getpath([{\"start\":1,\"end\":4}])" (Lean.Json.str "abcdef") with
  | .ok out => out == Outcome.ok [.str "bcd"]
  | .error _ => false

#guard match run ".[1:3] = \"XY\"" (Lean.Json.str "abcdef") with
  | .ok { outputs := [], error? := some (.typeError "Cannot update string slices") } => true
  | _ => false

#guard match run "del(.[1:3])" (Lean.Json.str "abcdef") with
  | .ok { outputs := [], error? := some (.typeError "Cannot delete fields from string") } => true
  | _ => false

#guard match run ".[1:3] = 99" sliceArr4 with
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

end SlicePaths

/-! ## 15. Shared-cursor `input` / `inputs` API (`Silmaril.Formats.Jq.Stream`) -/

section SharedCursorStream

open Silmaril.Formats.Jq.Stream

private def streamVals (xs : List Int) : InputStream Lean.Json :=
  xs.map fun n => .value (jNum n)

-- Shared cursor threaded across `,` and binary `+`:
#guard match runStream "input, input" (.null : Lean.Json) (streamVals [1, 2, 3]) with
  | .ok r => r == StreamOutcome.ok [jNum 1, jNum 2] (streamVals [3])
  | .error _ => false

#guard match runStream "input + input" (.null : Lean.Json) (streamVals [1, 2, 3]) with
  | .ok r => r == StreamOutcome.ok [jNum 3] (streamVals [3])
  | .error _ => false

-- Lazy `inputs | ...` with `label`/`break` leaves unpulled `4` in the shared cursor:
#guard match runStream
    "([label $out | inputs | if . > 2 then break $out else . end]), input"
    (.null : Lean.Json) (streamVals [1, 2, 3, 4]) with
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
    runStreamLoop c (streamVals [1, 2, 3, 4]) ==
      StreamOutcome.ok [jArr [jNum 1, jNum 2], jArr [jNum 3, jNum 4]] []
  | .error _ => false

-- Conservative static `mayPullStream` check (plain filters `false`; untaken branches / pulling `def`s `true`):
#guard (compile "1 + 2").map (fun c => mayPullStream c.expr) == .ok false
#guard (compile "def f: . + 1; f").map (fun c => mayPullStream c.expr) == .ok false
#guard (compile "def f: input; f").map (fun c => mayPullStream c.expr) == .ok true
#guard (compile "if false then input else 1 end").map (fun c => mayPullStream c.expr) == .ok true

end SharedCursorStream

end Silmaril.Formats.Jq.DocExamples
