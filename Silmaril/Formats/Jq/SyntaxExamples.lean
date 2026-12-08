module

public import Silmaril.Formats.Jq.Tactic

/-!
# Examples for `jq"..."`, `jq_cert"..."`, `jq_eval`, cache theorems, and opt-in hooks

All expected query outputs are cross-checked against the pinned official `jq-1.8.1`
Linux binary (`jq-linux-amd64`, SHA-256 `020468de7539ce70ef1bceaf7cde2e8c4f2ca6c3afb84642aabc5c97d9fc2a0d`).

Every proof in this file is kernel-checked (standard axioms only).

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Formats.Jq.SyntaxExamples

open Silmaril.Formats.Jq
open scoped Silmaril.Formats.Jq.Syntax

/-! ## 1. Compile-time `jq"..."` macro (`Expr` and `Compiled`) -/

/-- Default elaboration produces `Expr` with exact `jq` 1.8.1 precedence. -/
theorem jqLit_precedence :
    jq".a, .b | .x" =
      Expr.pipe
        (Expr.comma (Expr.field .identity "a" false) (Expr.field .identity "b" false))
        (Expr.field .identity "x" false) := rfl

/-- When `Compiled` is expected, `jq"..."` elaborates directly to `Compiled`. -/
def compiledAdd : Compiled := jq"1 + 2 * 3"

theorem compiledAdd_source : compiledAdd.source = "1 + 2 * 3" := rfl

/-! ## 2. Kernel-certified `jq_cert"..."` (`ParsedQuery`) -/

/-- Pre-parsed query bundled with a kernel-checked `rfl` parse certificate. -/
def certMapAdd : ParsedQuery := jq_cert"map(. + 10)"

theorem certMapAdd_parse : parse "map(. + 10)" = .ok certMapAdd.compiled.expr :=
  certMapAdd.parse_eq

/-! ## 3. Kernel-checked `jq_eval` tactic proofs -/

/-- Kernel-checked evaluation of `map(. + 10)` on `[1, 2, 3]` over `Lean.Json` (pinned `jq-1.8.1`: `[11,12,13]`). -/
theorem eval_map_add_lean :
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

/-- Kernel-checked evaluation of `[(1, error("boom"))?]` (pinned `jq-1.8.1`: `[1]`). -/
theorem eval_optional_preserves_prior_outputs :
    eval Env.empty jq"[(1, error(\"boom\"))?]" (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkArray (V := Lean.Json) [JsonCarrier.mkNumber (Num.ofNat 1)]) := by
  jq_eval

/-- Kernel-checked evaluation of `(null, false) // 42` (pinned `jq-1.8.1`: `42`). -/
theorem eval_definedOr_fallback :
    eval Env.empty jq"(null, false) // 42" (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 42)) := by
  jq_eval

/-- Carrier-polymorphic kernel-checked evaluation of `if false then 0 end` over any `LawfulJsonCarrier`. -/
theorem eval_if_no_else_poly {V : Type} [JsonCarrier V] [LawfulJsonCarrier V] (v : V) :
    eval (Env.empty (V := V)) jq"if false then 0 end" v = Outcome.pure v := by
  jq_eval

/-- Kernel-checked evaluation using `$who` from `Env`. -/
theorem eval_env_var_concat :
    eval { bindings := [("who", JsonCarrier.mkString (V := Lean.Json) "world")] }
      jq"\"hi \" + $who" (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkString (V := Lean.Json) "hi world") := by
  jq_eval

/-! ## 4. Tested cache theorem workflow (parse cache + sub-filter eval cache) -/

/-- Parse-cache theorem: `certMapAdd.run_eq` turns `run "map(. + 10)"` into `eval` without re-parsing. -/
theorem run_map_add_via_parse_cache :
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
  exact congrArg Except.ok eval_map_add_lean

/-- Cached sub-filter evaluation theorem: `[1, 2, 3] | .[] | select(. > 1)` yields `[2, 3]`. -/
theorem cached_select_gt_one :
    eval Env.empty jq".[] | select(. > 1)"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkNumber (Num.ofNat 3) ]) =
    Outcome.ok
      [ JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 2),
        JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 3) ] := by
  jq_eval

/-- Reuse `cached_select_gt_one` inside `[.[] | select(. > 1)]` via `eval_array_cached`
(pinned `jq-1.8.1`: `[2,3]`). -/
theorem eval_array_using_cached_select :
    eval Env.empty jq"[.[] | select(. > 1)]"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkNumber (Num.ofNat 3) ]) =
    Outcome.pure (JsonCarrier.mkArray (V := Lean.Json)
      [ JsonCarrier.mkNumber (Num.ofNat 2),
        JsonCarrier.mkNumber (Num.ofNat 3) ]) :=
  eval_array_cached cached_select_gt_one

/-- Reuse `cached_select_gt_one` inside a downstream pipe `(.[] | select(. > 1)) | . + 10`
via `eval_pipe_cached` + `jq_eval`. -/
theorem eval_pipe_using_cached_select :
    eval Env.empty jq"(.[] | select(. > 1)) | . + 10"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkNumber (Num.ofNat 3) ]) =
    Outcome.ok
      [ JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 12),
        JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 13) ] := by
  rw [eval_pipe_cached cached_select_gt_one]
  jq_eval

/-! ## 5. Opt-in extension hooks (`@[jq_eval]` and `jq_eval [...]`) -/

/-- A symbolic domain value with a custom `JsonCarrier` view registered via `@[jq_eval]`. -/
def sampleRecord {V : Type} [JsonCarrier V] : V :=
  JsonCarrier.mkObject
    [ ("a", JsonCarrier.mkNumber (Num.ofNat 1)),
      ("b", JsonCarrier.mkNumber (Num.ofNat 2)) ]

/-- Downstream modules can opt in to `jq_eval` with `jq_eval [h]` for abstract/custom object views. -/
theorem eval_record_projection_via_hook {V : Type} [JsonCarrier V] [LawfulJsonCarrier V]
    (hView : JsonCarrier.view (sampleRecord (V := V)) =
      .object [ ("a", JsonCarrier.mkNumber (Num.ofNat 1)),
                ("b", JsonCarrier.mkNumber (Num.ofNat 2)) ])
    (hNum : ∀ n, JsonCarrier.view (JsonCarrier.mkNumber (V := V) n) = .number n) :
    eval (Env.empty (V := V)) jq"{x: .a, y: (.b + 3)}" (sampleRecord (V := V)) =
    Outcome.pure (JsonCarrier.mkObject
      [ ("x", JsonCarrier.mkNumber (Num.ofNat 1)),
        ("y", JsonCarrier.mkNumber (Num.ofNat 5)) ]) := by
  jq_eval [hView, hNum]

/-- Opt-in `@[jq_eval]` attribute registration: tagging a cached evaluation theorem makes plain
`jq_eval` pick it up automatically. -/
@[jq_eval] theorem cached_sample_const :
    eval Env.empty jq"1 + 2 * 3" (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 7)) := by
  jq_eval

theorem eval_uses_registered_jq_eval_hook :
    eval Env.empty jq"(1 + 2 * 3) | . + 1" (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 8)) := by
  jq_eval

/-! ## 6. Kernel-checked lexical binding (`as`) with `jq"..."` and `jq_eval` -/

/-- Kernel-checked evaluation of `. as $x | $x + 1` on `5` (pinned `jq-1.8.1`: `6`). -/
theorem eval_as_binding_lean :
    eval Env.empty jq". as $x | $x + 1" (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 5)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 6)) := by
  jq_eval

/-- Kernel-checked lexical shadowing: `. as $x | ($x + 1) as $x | $x` on `1` (pinned `jq-1.8.1`: `2`). -/
theorem eval_as_shadowing_lean :
    eval Env.empty jq". as $x | ($x + 1) as $x | $x"
      (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 1)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 2)) := by
  jq_eval

/-! ## 7. Kernel-checked `reduce` and `foreach` with `jq"..."` and `jq_eval` -/

/-- Kernel-checked `reduce .[] as $x (0; . + $x)` on `[1, 2, 3, 4]` (pinned `jq-1.8.1`: `10`). -/
theorem eval_reduce_sum_lean :
    eval Env.empty jq"reduce .[] as $x (0; . + $x)"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2),
          JsonCarrier.mkNumber (Num.ofNat 3),
          JsonCarrier.mkNumber (Num.ofNat 4) ]) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 10)) := by
  jq_eval

/-- Kernel-checked `[foreach .[] as $x (0; . + $x)]` on `[1, 2, 3]` (pinned `jq-1.8.1`: `[1, 3, 6]`). -/
theorem eval_foreach_running_sum_lean :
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

/-! ## 8. Kernel-checked scoped `def` filters with `jq"..."` and `jq_eval` -/

/-- Kernel-checked `def inc: . + 1; inc` on `5` (pinned `jq-1.8.1`: `6`). -/
theorem eval_def_inc_lean :
    eval Env.empty jq"def inc: . + 1; inc"
      (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 5)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 6)) := by
  jq_eval

/-- Kernel-checked `def addn($n): . + $n; addn(3)` on `5` (pinned `jq-1.8.1`: `8`). -/
theorem eval_def_addn_lean :
    eval Env.empty jq"def addn($n): . + $n; addn(3)"
      (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 5)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 8)) := by
  jq_eval

/-! ## 9. Kernel-checked path tracking and `|=` update with `jq"..."` and `jq_eval` -/

/-- Kernel-checked `path(.[] )` on `[10, 20]` (pinned `jq-1.8.1`: `[0]`, `[1]`). -/
theorem eval_path_iter_lean :
    eval Env.empty jq"path(.[])"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 10),
          JsonCarrier.mkNumber (Num.ofNat 20) ]) =
    Outcome.ok
      [ JsonCarrier.mkArray (V := Lean.Json) [JsonCarrier.mkNumber (Num.ofNat 0)],
        JsonCarrier.mkArray (V := Lean.Json) [JsonCarrier.mkNumber (Num.ofNat 1)] ] := by
  jq_eval

/-- Kernel-checked `.[] |= . + 1` on `[1, 2, 3]` (pinned `jq-1.8.1`: `[2, 3, 4]`). -/
theorem eval_update_iter_lean :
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

/-! ## 10. Kernel-checked recursive descent (`..`, `path(..)`) with `jq"..."` and `jq_eval` -/

/-- Kernel-checked `[..]` on `[1, 2]` (pinned `jq-1.8.1`: `[[1, 2], 1, 2]`). -/
theorem eval_recurse_array_lean :
    eval Env.empty jq"[..]"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2) ]) =
    Outcome.pure (JsonCarrier.mkArray (V := Lean.Json)
      [ JsonCarrier.mkArray (V := Lean.Json)
          [ JsonCarrier.mkNumber (Num.ofNat 1),
            JsonCarrier.mkNumber (Num.ofNat 2) ],
        JsonCarrier.mkNumber (Num.ofNat 1),
        JsonCarrier.mkNumber (Num.ofNat 2) ]) := by
  jq_eval

/-- Kernel-checked `[path(..)]` on `[1, 2]` (pinned `jq-1.8.1`: `[[], [0], [1]]`). -/
theorem eval_path_recurse_array_lean :
    eval Env.empty jq"[path(..)]"
      (JsonCarrier.mkArray (V := Lean.Json)
        [ JsonCarrier.mkNumber (Num.ofNat 1),
          JsonCarrier.mkNumber (Num.ofNat 2) ]) =
    Outcome.pure (JsonCarrier.mkArray (V := Lean.Json)
      [ JsonCarrier.mkArray (V := Lean.Json) [],
        JsonCarrier.mkArray (V := Lean.Json) [JsonCarrier.mkNumber (Num.ofNat 0)],
        JsonCarrier.mkArray (V := Lean.Json) [JsonCarrier.mkNumber (Num.ofNat 1)] ]) := by
  jq_eval

/-! ## 11. Kernel-checked string interpolation and `@format` with `jq"..."` and `jq_eval` -/

/-- Kernel-checked `"hi \(.)"` on `"jq"` (pinned `jq-1.8.1`: `"hi jq"`). -/
theorem eval_string_interp_lean :
    eval Env.empty jq"\"hi \\(.)\"" (JsonCarrier.mkString (V := Lean.Json) "jq") =
    Outcome.pure (JsonCarrier.mkString (V := Lean.Json) "hi jq") := by
  jq_eval

/-- Kernel-checked `@html` on `"<a>&b"` (pinned `jq-1.8.1`: `"&lt;a&gt;&amp;b"`). -/
theorem eval_format_html_lean :
    eval Env.empty jq"@html" (JsonCarrier.mkString (V := Lean.Json) "<a>&b") =
    Outcome.pure (JsonCarrier.mkString (V := Lean.Json) "&lt;a&gt;&amp;b") := by
  jq_eval

/-! ## 12. Kernel-checked `/` and `%` with `jq"..."` and `jq_eval` -/

/-- Kernel-checked `10 / 4` (pinned `jq-1.8.1`: `2.5`). -/
theorem eval_div_exact_lean :
    eval Env.empty jq"10 / 4" (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) ⟨25, -1⟩) := by
  jq_eval

/-- Kernel-checked `10 % 3` (pinned `jq-1.8.1`: `1`). -/
theorem eval_mod_exact_lean :
    eval Env.empty jq"10 % 3" (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkNumber (V := Lean.Json) (Num.ofNat 1)) := by
  jq_eval

/-! ## 13. Kernel-checked `label`/`break` with `jq"..."` and `jq_eval` -/

/-- Kernel-checked `[label $out | (1, 2, break $out, 3)]` (pinned `jq-1.8.1`: `[1, 2]`). -/
theorem eval_label_break_lean :
    eval Env.empty jq"[label $out | (1, 2, break $out, 3)]"
      (JsonCarrier.mkNull (V := Lean.Json)) =
    Outcome.pure (JsonCarrier.mkArray (V := Lean.Json)
      [ JsonCarrier.mkNumber (Num.ofNat 1),
        JsonCarrier.mkNumber (Num.ofNat 2) ]) := by
  jq_eval

/-! ## 14. Kernel-checked slice path update with `jq"..."` and `jq_eval` -/

/-- Kernel-checked `.[1:3] = [99]` on `[10, 20, 30, 40]` (pinned `jq-1.8.1`: `[10, 99, 40]`). -/
theorem eval_slice_set_lean :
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

end Silmaril.Formats.Jq.SyntaxExamples
