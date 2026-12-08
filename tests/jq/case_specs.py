"""Declarative repo-owned test case specifications for the jq 1.8.1 oracle suite.

This module contains only compact, self-contained test inputs and claim metadata.
Expected observable outputs (exit_code, stdout, stderr) are captured from the
verified official jqlang/jq jq-1.8.1 release binary by `oracle.py generate` and
pinned in `fixtures/query.jsonl` and `fixtures/cli.jsonl`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any


@dataclass(frozen=True)
class CaseSpec:
    id: str
    suite: str  # "query" | "cli"
    family: str
    description: str
    argv: list[str]
    stdin: bytes = b""
    env: dict[str, str] = field(default_factory=dict)
    files: dict[str, bytes] = field(default_factory=dict)
    # Direct query-core invocation payload (for query cases or simple filters):
    query_filter: str | None = None
    query_input_json: str | None = None
    query_env: dict[str, Any] = field(default_factory=dict)
    # Lean implementation claim metadata (UNVERIFIED until Lean diff passes):
    #   query_core:    "claimed" | "diverges" | "unsupported" | "n/a"
    #   cli_spec:      "claimed" | "parameterized" | "not_modeled" | "n/a"
    #   cli_jsoncodec: "claimed" | "parameterized" | "diverges" | "unsupported" | "n/a"
    #   exec_tier:
    #     "codec_identity"        -> runnable on JsonCodec.identityBackend alone (filter '.' or early-exit)
    #     "codec_stream_identity" -> runnable on JsonCodec.identityStreamBackend alone ('inputs' pull)
    #     "e2e_apps_jq"           -> requires Silmaril.Apps.Jq (Cli.Jq + JsonCodec + Formats.Jq, PR #9690/#9676)
    #     "e2e_requires_future"   -> requires unimplemented or divergent behavior
    query_core: str = "n/a"
    cli_spec: str = "n/a"
    cli_jsoncodec: str = "n/a"
    exec_tier: str = "e2e_apps_jq"
    stdout_compare: str = "exact"  # "exact" | "stream_errors_shape"
    divergence_reason: str | None = None


def qcase(
    id: str,
    family: str,
    description: str,
    flt: str,
    inp: str,
    *,
    extra_argv: list[str] | None = None,
    query_env: dict[str, Any] | None = None,
    query_core: str = "claimed",
    cli_jsoncodec: str = "claimed",
    divergence_reason: str | None = None,
) -> CaseSpec:
    """Helper for query-suite cases (compact JSON output, single JSON input)."""
    argv = ["-c"] + (extra_argv or []) + [flt]
    tier = (
        "e2e_apps_jq"
        if query_core == "claimed" and cli_jsoncodec == "claimed"
        else "e2e_requires_future"
    )
    return CaseSpec(
        id=id,
        suite="query",
        family=family,
        description=description,
        argv=argv,
        stdin=(inp + "\n").encode("utf-8"),
        query_filter=flt,
        query_input_json=inp,
        query_env=query_env or {},
        query_core=query_core,
        cli_spec="claimed",
        cli_jsoncodec=cli_jsoncodec,
        exec_tier=tier,
        divergence_reason=divergence_reason,
    )


def ccase(
    id: str,
    family: str,
    description: str,
    argv: list[str],
    stdin: bytes | str = b"",
    *,
    env: dict[str, str] | None = None,
    files: dict[str, bytes | str] | None = None,
    query_core: str = "claimed",
    cli_spec: str = "claimed",
    cli_jsoncodec: str = "claimed",
    exec_tier: str = "codec_identity",
    stdout_compare: str = "exact",
    divergence_reason: str | None = None,
) -> CaseSpec:
    """Helper for CLI-suite cases."""
    stdin_bytes = stdin.encode("utf-8") if isinstance(stdin, str) else stdin
    norm_files: dict[str, bytes] = {}
    for k, v in (files or {}).items():
        norm_files[k] = v.encode("utf-8") if isinstance(v, str) else v
    return CaseSpec(
        id=id,
        suite="cli",
        family=family,
        description=description,
        argv=argv,
        stdin=stdin_bytes,
        env=env or {},
        files=norm_files,
        query_core=query_core,
        cli_spec=cli_spec,
        cli_jsoncodec=cli_jsoncodec,
        exec_tier=exec_tier,
        stdout_compare=stdout_compare,
        divergence_reason=divergence_reason,
    )


QUERY_CASES: list[CaseSpec] = [
    # --- identity_indexing ---
    qcase("q.id.object", "identity_indexing", "Identity on sorted object", ".", '{"a":1,"b":true}'),
    qcase("q.id.null", "identity_indexing", "Identity on null", ".", "null"),
    qcase("q.field.basic", "identity_indexing", "Simple field lookup", ".foo", '{"foo":42}'),
    qcase("q.field.quoted", "identity_indexing", "Quoted field with hyphen", '."foo-bar"', '{"foo-bar":"ok"}'),
    qcase("q.field.nested", "identity_indexing", "Chained nested field lookup", ".a.b.c", '{"a":{"b":{"c":7}}}'),
    qcase("q.field.missing", "identity_indexing", "Missing field yields null", ".missing", '{"a":1}'),
    qcase("q.field.on_null", "identity_indexing", "Field on null yields null", ".a.b", "null"),
    qcase("q.index.pos", "identity_indexing", "Positive array index", ".[1]", "[10,20,30]"),
    qcase("q.index.neg", "identity_indexing", "Negative array index", ".[-1]", "[10,20,30]"),
    qcase("q.index.oob", "identity_indexing", "Out-of-bounds array index yields null", ".[9]", "[10,20]"),
    qcase("q.index.trunc_pos", "identity_indexing", "Positive fractional index truncates toward zero", ".[1.9]", "[10,20,30]"),
    qcase("q.index.trunc_neg", "identity_indexing", "Negative fractional index truncates toward zero", ".[-1.9]", "[10,20,30]"),
    qcase("q.slice.array", "identity_indexing", "Array slice [1:3]", ".[1:3]", "[0,1,2,3,4]"),
    qcase("q.slice.open_end", "identity_indexing", "Array slice open end [2:]", ".[2:]", "[0,1,2,3]"),
    qcase("q.slice.open_start", "identity_indexing", "Array slice open start [:2]", ".[:2]", "[0,1,2,3]"),
    qcase("q.slice.neg", "identity_indexing", "Array slice negative start [-2:]", ".[-2:]", "[0,1,2,3]"),
    qcase("q.slice.frac", "identity_indexing", "Array slice floor(start)/ceil(end)", ".[1.2:2.1]", "[0,1,2,3,4]"),
    qcase("q.slice.string_unicode", "identity_indexing", "Unicode codepoint string slice", ".[1:3]", '"aé😀z"'),
    qcase("q.iter.array", "identity_indexing", "Array iterator .[]", ".[]", "[1,2,3]"),
    qcase("q.iter.object_sorted", "identity_indexing", "Object iterator on sorted keys", ".[]", '{"a":1,"b":2}'),
    qcase("q.postfix.chain", "identity_indexing", "Chained field and index", ".a[1].b", '{"a":[{"b":1},{"b":2}]}'),

    # --- pipe_comma_precedence ---
    qcase("q.comma.basic", "pipe_comma_precedence", "Comma produces multiple outputs", ".a, .b", '{"a":1,"b":2}'),
    qcase("q.prec.comma_before_pipe", "pipe_comma_precedence", "Comma binds tighter than pipe", ".a, .b | . + 10", '{"a":1,"b":2}'),
    qcase("q.prec.pipe_chain", "pipe_comma_precedence", "Chained pipe evaluation", "1 | . + 2 | . * 3", "null"),
    qcase("q.prec.parens_comma", "pipe_comma_precedence", "Parenthesized comma inside pipe", "(1, 2) | (. * 10, . * 100)", "null"),

    # --- literals_escapes ---
    qcase("q.lit.primitives", "literals_escapes", "Primitive literals via comma", "null, true, false, 0, -42, 1.5", "null"),
    qcase("q.lit.string_escapes", "literals_escapes", "String escapes and surrogate pair", '"a\\nb\\t\\u0041\\uD83D\\uDE00"', "null"),

    # --- constructors ---
    qcase("q.ctor.array_empty", "constructors", "Empty array constructor", "[]", "null"),
    qcase("q.ctor.array_collect", "constructors", "Array constructor collects stream", "[.[] | . + 1]", "[1,2,3]"),
    qcase("q.ctor.obj_empty", "constructors", "Empty object constructor", "{}", "null"),
    qcase("q.ctor.obj_shorthand", "constructors", "Object shorthand {a, b}", "{a, b}", '{"a":1,"b":2,"c":3}'),
    qcase("q.ctor.obj_computed_key", "constructors", "Object computed key", "{(.k): .v}", '{"k":"x","v":9}'),
    qcase("q.ctor.obj_dict_pipe", "constructors", "Pipe inside object value (DictExpr)", "{a: .x | . + 1}", '{"x":5}'),
    qcase("q.ctor.obj_cartesian", "constructors", "Cartesian product in object constructor", "{a: (1, 2), b: (3, 4)}", "null"),
    qcase("q.ctor.obj_dup_key", "constructors", "Last-wins duplicate keys in object constructor", "{a: 1, a: 2}", "null"),

    # --- error_handling ---
    qcase("q.err.field_on_num", "error_handling", "Field access on number is runtime error", ".foo", "42"),
    qcase("q.err.opt_field", "error_handling", "Optional field access suppresses error", ".foo?", "42"),
    qcase("q.err.opt_iter", "error_handling", "Optional iterator suppresses error", ".[]?", "42"),
    qcase("q.err.try_catch", "error_handling", "try/catch intercepts runtime error", 'try .foo catch "caught"', "42"),
    qcase("q.err.try_partial_stream", "error_handling", "try/catch preserves outputs emitted before error", 'try (1, .foo, 2) catch "err"', "42"),
    qcase("q.err.error_builtin", "error_handling", "error/1 raises runtime error", 'error("boom")', "null"),
    qcase("q.err.try_error_builtin", "error_handling", "try/catch receives error/1 message", 'try error("boom") catch .', "null"),
    qcase("q.err.compile_syntax", "error_handling", "Syntax error fails at compile time (exit 3)", ". +", "null"),

    # --- control_flow ---
    qcase("q.ctrl.empty", "control_flow", "empty produces zero outputs", "empty", "1"),
    qcase("q.ctrl.select", "control_flow", "select filters stream", "[.[] | select(. > 2)]", "[1,2,3,4]"),
    qcase("q.ctrl.if_elif_else", "control_flow", "if/elif/else chain", 'if . > 0 then "pos" elif . < 0 then "neg" else "zero" end', "-3"),
    qcase("q.ctrl.if_no_else", "control_flow", "if without else defaults to identity", 'if . > 0 then "pos" end', "-3"),
    qcase("q.ctrl.alt_null_false", "control_flow", "Defined-or // skips null and false", '(null // "a"), (false // "b"), (0 // "c"), ("" // "d")', "null"),
    qcase("q.ctrl.alt_empty", "control_flow", "Defined-or // falls back on empty", 'empty // "fallback"', "null"),
    qcase("q.ctrl.and_or_short_circuit", "control_flow", "and/or short-circuit before error", '(false and error("no")), (true or error("no"))', "null"),
    qcase("q.ctrl.not", "control_flow", "not on falsy and truthy values", "[null, false, true, 0, \"\", []] | map(not)", "null"),
    qcase("q.ctrl.reduce", "control_flow", "reduce aggregation (#9744)", "reduce .[] as $x (0; . + $x)", "[1,2,3,4]"),
    qcase("q.ctrl.foreach", "control_flow", "foreach stateful stream fold with extract (#9744)", "[foreach .[] as $x (0; . + $x; [., $x])]", "[1,2,3]"),
    qcase("q.ctrl.label_break_trunc", "control_flow", "label/break truncates stream preserving prior outputs (#9885)", "[label $out | (1, 2, break $out, 3)]", "null"),
    qcase("q.ctrl.label_nested_scope", "control_flow", "Nested label scopes break only to matching label (#9885)", "[label $outer | (1, (label $inner | (2, break $inner, 3)), 4, break $outer, 5)]", "null"),
    qcase("q.ctrl.label_foreach_break", "control_flow", "Early break inside foreach preserves emitted prefix (#9885)", "[label $out | foreach .[] as $x (0; . + $x; if . > 3 then break $out else . end)]", "[1,2,3,4]"),
    qcase("q.ctrl.label_try_catch", "control_flow", "try/catch intercepts break signal in jq 1.8.1 (#9885)", '[label $out | try (1, break $out, 2) catch "caught"]', "null"),
    qcase(
        "q.ctrl.break_unbound_diverge",
        "control_flow",
        "Unbound break $missing: runtime exit 5 in Lean vs compile error exit 3 in jq 1.8.1 (#9885)",
        "break $missing",
        "null",
        query_core="diverges",
        divergence_reason="Unbound break $missing is reported as a runtime EvalError.breakLabel (exit 5) in Formats.Jq rather than a compile-time error (exit 3) in jq 1.8.1.",
    ),

    # --- comparisons ---
    qcase("q.cmp.type_order", "comparisons", "jq total order across JSON types", '[null < false, false < true, true < 0, 0 < "", "" < [], [] < {}]', "null"),
    qcase("q.cmp.num_eq", "comparisons", "Numeric equality 1 == 1.0", "[1 == 1.0, 1 != 2, -0 == 0]", "null"),
    qcase("q.cmp.array_lex", "comparisons", "Lexicographic array comparison", "[[1,2] < [1,3], [1,2] < [1,2,0], [1,2] == [1,2]]", "null"),
    qcase("q.cmp.obj_eq", "comparisons", "Object equality is key-order independent", '{"a":1,"b":2} == {"b":2,"a":1}', "null"),

    # --- arithmetic ---
    qcase("q.arith.prec", "arithmetic", "Arithmetic precedence and unary minus", "[1 + 2 * 3, (1 + 2) * 3, -(1 + 2), 10 - 3 - 2]", "null"),
    qcase("q.arith.add_overload", "arithmetic", "Overloaded + on null, string, array, object", '[null + 1, 1 + null, "a" + "b", [1] + [2,3], {"a":1} + {"b":2}, {"a":1} + {"a":2}]', "null"),
    qcase("q.arith.sub_array", "arithmetic", "Array subtraction removes matching elements", "[1,2,3,2,1] - [2]", "null"),
    qcase("q.arith.mul_string", "arithmetic", "String repetition and negative multiplier yields null", '["ab" * 3, "ab" * 0, "ab" * -1]', "null"),
    qcase("q.arith.mul_object", "arithmetic", "Recursive object merge with *", '{"a":{"x":1},"b":2} * {"a":{"y":3}}', "null"),
    qcase("q.arith.div_exact", "arithmetic", "Exact terminating decimal division (#9879)", "10 / 4", "null"),
    qcase("q.arith.div_exact_frac", "arithmetic", "Terminating decimal division with negatives and integers (#9879)", "[1 / 8, 10 / 2, -9 / 4]", "null"),
    qcase("q.arith.mod_pos", "arithmetic", "Positive integer modulo (#9879)", "10 % 3", "null"),
    qcase("q.arith.mod_sign_trunc", "arithmetic", "Modulo dividend sign and truncation toward zero (#9879)", "[-10 % 3, 10 % -3, -10 % -3, 5.9 % 2.1]", "null"),
    qcase("q.arith.div_zero_err", "arithmetic", "Division by zero raises runtime error (#9879)", "1 / 0", "null"),
    qcase("q.arith.mod_zero_err", "arithmetic", "Modulo by zero raises runtime error (#9879)", "1 % 0", "null"),
    qcase("q.arith.str_split", "arithmetic", "String splitting via / (#9879)", '["a,b,c" / ",", "abc" / "", "" / ","]', "null"),

    # --- builtins_core ---
    qcase("q.builtin.type", "builtins_core", "type on all 6 JSON types", "[null, false, 1, \"s\", [], {}] | map(type)", "null"),
    qcase("q.builtin.length", "builtins_core", "length on null, string (Unicode), array, object, negative num", '[null, "aé😀", [1,2], {"a":1,"b":2}, -5] | map(length)', "null"),
    qcase("q.builtin.keys_sorted", "builtins_core", "keys returns sorted object keys and array indices", '[({"b":1,"a":2} | keys), ([10,20,30] | keys)]', "null"),
    qcase("q.builtin.values", "builtins_core", "values filters out null", "[1, null, false, 0, null] | [.[] | values]", "null"),
    qcase("q.builtin.has", "builtins_core", "has on object and array", '[({"a":1} | has("a")), ({"a":1} | has("b")), ([10,20] | has(1)), ([10,20] | has(-1))]', "null"),
    qcase("q.builtin.map", "builtins_core", "map transforms array elements", "map(. * 2)", "[1,2,3]"),
    qcase("q.builtin.first_last", "builtins_core", "first/last 0-arity and 1-arity", "[first, last, first(.[] | select(. > 1)), last(.[] | select(. < 3))]", "[1,2,3]"),
    qcase("q.builtin.reverse", "builtins_core", "reverse on array", "reverse", "[1,2,3]"),

    # --- variables ---
    qcase(
        "q.var.arg_str",
        "variables",
        "External string variable via --arg",
        "$x",
        "null",
        extra_argv=["--arg", "x", "hello"],
        query_env={"x": "hello"},
    ),
    qcase(
        "q.var.argjson_num",
        "variables",
        "External JSON variable via --argjson",
        "$n + 1",
        "null",
        extra_argv=["--argjson", "n", "41"],
        query_env={"n": 41},
    ),
    qcase("q.var.as_binding", "variables", "Lexical variable binding via as (#9736)", ". as $x | $x + 1", "5"),
    qcase("q.var.as_array_destr", "variables", "Array destructuring pattern (#9736)", ". as [$a, $b] | [$b, $a]", "[10,20,30]"),
    qcase("q.var.as_obj_destr", "variables", "Object key and shorthand destructuring (#9736)", ". as {a: $x, $b} | [$x, $b]", '{"a":1,"b":2,"c":3}'),
    qcase("q.var.as_nested_destr", "variables", "Nested object/array destructuring (#9736)", ". as {a: [$x, $y]} | $x + $y", '{"a":[3,4]}'),
    qcase("q.var.as_alt_destr", "variables", "Alternative destructuring ?// fallback (#9736)", ". as [$a, $b] ?// {a: $a, b: $b} | [$a, $b]", '{"a":7,"b":8}'),
    qcase("q.var.as_shadow", "variables", "Lexical shadowing with as (#9736)", "1 as $x | (2 as $x | $x), $x", "null"),

    # --- numbers_ieee754 (explicitly divergent from exact decimal) ---
    qcase(
        "q.num.ieee754_large_int",
        "numbers_ieee754",
        "IEEE-754 binary64 precision loss above 2^53",
        "9007199254740993 + 1",
        "null",
        query_core="diverges",
        cli_jsoncodec="diverges",
        divergence_reason="jq 1.8.1 uses IEEE-754 binary64 for arithmetic; Formats.Jq Num and Lean.JsonNumber use exact decimal.",
    ),
    qcase(
        "q.num.ieee754_float_add",
        "numbers_ieee754",
        "IEEE-754 binary64 0.1 + 0.2 representation",
        "0.1 + 0.2",
        "null",
        query_core="diverges",
        cli_jsoncodec="diverges",
        divergence_reason="jq 1.8.1 binary64 yields 0.30000000000000004; Formats.Jq exact decimal yields 0.3.",
    ),
    qcase(
        "q.num.div_nonterm_precision_diverge",
        "numbers_ieee754",
        "Non-terminating 1 / 7: Lean 16-digit decimal truncation vs jq 1.8.1 binary64 (#9879)",
        "1 / 7",
        "null",
        query_core="diverges",
        divergence_reason="Formats.Jq Num.div? truncates non-terminating decimals at defaultDivPrecision := 16 (0.1428571428571428) instead of jq 1.8.1 binary64 rounding (0.14285714285714285).",
    ),
    qcase(
        "q.num.mod_bigint_diverge",
        "numbers_ieee754",
        "Modulo above int64 range: Lean arbitrary-precision vs jq 1.8.1 int64 clamp (#9879)",
        "99999999999999999999 % 7",
        "null",
        query_core="diverges",
        divergence_reason="Formats.Jq Num.mod? uses arbitrary-precision Int (10^20 - 1 mod 7 = 1) instead of jq 1.8.1 int64 saturation (INT64_MAX mod 7 = 0).",
    ),

    # --- key_order_dup (explicitly divergent on Lean.Json carrier) ---
    qcase(
        "q.obj.keys_unsorted_order",
        "key_order_dup",
        "keys_unsorted preserves insertion order in jq 1.8.1",
        "keys_unsorted",
        '{"b":1,"a":2}',
        query_core="diverges",
        cli_jsoncodec="diverges",
        divergence_reason="Lean.Json.obj sorts keys in Ord String tree order; Json.Tree.Rfc preserves insertion order.",
    ),
    qcase(
        "q.obj.dup_input_keys",
        "key_order_dup",
        "Duplicate keys in JSON input collapse last-wins in jq 1.8.1",
        ".",
        '{"a":1,"a":2}',
        query_core="diverges",
        cli_jsoncodec="diverges",
        divergence_reason="Lean.Json.parse rejects duplicate object keys (exit 5) instead of jq 1.8.1 last-wins.",
    ),

    # --- def_scoped (limited scoped def, #9757; bounded call-depth fuel := 64) ---
    qcase("q.def.basic", "def_scoped", "Zero-arity scoped def (#9757)", "def inc: . + 1; inc", "5"),
    qcase("q.def.arity_overload", "def_scoped", "Arity overloading f/0 vs f/1 (#9757)", "def f: . + 1; def f($x): . + $x; [f, f(10)]", "5"),
    qcase("q.def.closure_lexical", "def_scoped", "Lexical closure captures outer binding across shadowing (#9757)", "10 as $k | def addk: . + $k; 99 as $k | addk", "5"),
    qcase("q.def.filter_param", "def_scoped", "Call-by-name filter parameter f (#9757)", "def twice(f): f | f; twice(. * 2)", "3"),
    qcase("q.def.val_param_stream", "def_scoped", "Call-by-value generator parameter $x (#9757)", "def add($x): . + $x; [add(1, 2)]", "10"),
    qcase("q.def.bounded_recursion", "def_scoped", "Bounded recursion within defaultCallFuel := 64 (#9757)", "def fact: if . <= 1 then 1 else . * ((. - 1) | fact) end; fact", "5"),
    qcase(
        "q.def.fuel_limit_diverge",
        "def_scoped",
        "Recursion depth > 64 exceeds Lean bounded defaultCallFuel (diverges from upstream jq 1.8.1)",
        "def countdown: if . <= 0 then 0 else (. - 1) | countdown end; countdown",
        "70",
        query_core="diverges",
        divergence_reason="Scoped def uses bounded call-depth fuel (defaultCallFuel := 64) for total evaluation; depth > 64 returns EvalError.callDepthExceeded instead of upstream jq 1.8.1 recursion.",
    ),

    # --- paths_updates (#9836; slice paths and /=, %= explicitly deferred) ---
    qcase("q.upd.pipe_field", "paths_updates", "Update assignment |= on object field (#9836)", ".a |= . + 1", '{"a":1}'),
    qcase("q.path.iter", "paths_updates", "path(...) over field and array iterator (#9836)", "[path(.a, .b[])]", '{"a":1,"b":[10,20]}'),
    qcase("q.path.getpath", "paths_updates", "getpath with mixed object/array segments (#9836)", 'getpath(["a", 1])', '{"a":[10,20,30]}'),
    qcase("q.path.setpath_autovivify", "paths_updates", "setpath auto-vivifies null and null-pads array (#9836)", 'setpath(["a", 2]; "x")', "null"),
    qcase("q.path.delpaths_order", "paths_updates", "delpaths deletes multiple array indices in descending order (#9836)", "delpaths([[0], [2]])", "[10,20,30,40]"),
    qcase("q.path.del_multi_index", "paths_updates", "del(.[0], .[2]) preserves index-order deletion semantics (#9836)", "del(.[0], .[2])", "[10,20,30,40]"),
    qcase("q.path.del_object_key", "paths_updates", "del(.a) removes object key (#9836)", "del(.a)", '{"a":1,"b":2}'),
    qcase("q.upd.pipe_empty_delete", "paths_updates", "|= empty deletes filtered array elements in reverse index order (#9836)", "[1,2,3,4] | .[] |= (if . == 2 or . == 4 then empty else . * 10 end)", "null"),
    qcase("q.upd.set_root_rhs", "paths_updates", "Plain = evaluates RHS against original root input (#9836)", ".a = .b", '{"a":1,"b":2}'),
    qcase("q.upd.compound_ops", "paths_updates", "Compound assignment +=, -=, *=, //= (#9836)", "(.a += 2) | (.b -= 1) | (.c *= 3) | (.d //= 9)", '{"a":1,"b":5,"c":2,"d":null}'),
    qcase("q.upd.div_mod_assign", "paths_updates", "Division and modulo assignment /= and %= (#9879)", "(.a /= 2) | (.b %= 3)", '{"a":10,"b":10}'),
    qcase("q.upd.non_path_err", "paths_updates", "Non-path expression in path(...) raises runtime error (#9836)", "path(. + 1)", "1"),
    qcase("q.path.slice_encode_bounds", "paths_updates", "Slice path encoding with normal, omitted, negative, and fractional bounds (#9909)", "[path(.[1:3]), path(.[1:]), path(.[:2]), path(.[-2:]), path(.[1.2:2.8])] | map([.[0].start, .[0].end])", "[0,1,2,3]"),
    qcase("q.path.slice_getpath_array", "paths_updates", "getpath with typed slice segment on array (#9909)", 'getpath([{"start":1,"end":3}])', "[10,20,30,40]"),
    qcase("q.path.slice_getpath_string", "paths_updates", "getpath with typed slice segment on string (#9909)", 'getpath([{"start":1,"end":3}])', '"abcd"'),
    qcase("q.path.slice_getpath_omitted", "paths_updates", "getpath with omitted slice endpoints as null (#9909)", '[getpath([{"start":2,"end":null}]), getpath([{"start":null,"end":2}])]', "[10,20,30,40]"),
    qcase("q.upd.slice_set_splice", "paths_updates", "Array slice assignment splice shrink .[1:3] = [9] (#9909)", ".[1:3] = [9]", "[0,1,2,3]"),
    qcase("q.upd.slice_grow_pipe", "paths_updates", "Array slice |= splice grow (#9909)", ".[1:2] |= [9, 8, 7]", "[0,1,2]"),
    qcase("q.upd.slice_pipe_empty_del", "paths_updates", "Array slice |= empty deletes sliced range (#9909)", ".[1:3] |= empty", "[0,1,2,3]"),
    qcase("q.path.del_slice", "paths_updates", "del(.[1:3]) removes sliced range from array (#9909)", "del(.[1:3])", "[0,1,2,3]"),
    qcase("q.path.slice_bad_obj_err", "paths_updates", "Incomplete slice path object {\"start\":1} rejected with exit 5 (#9909)", 'getpath([{"start":1}])', "[0,1,2]"),
    qcase("q.upd.slice_string_err", "paths_updates", "String slice assignment raises runtime error (#9909)", '.[1:3] = "xy"', '"abcd"'),
    qcase("q.path.del_slice_string_err", "paths_updates", "String slice deletion raises runtime error (#9909)", "del(.[1:3])", '"abcd"'),
    qcase("q.upd.slice_non_array_rhs_err", "paths_updates", "Non-array RHS on array slice assignment raises runtime error (#9909)", ".[1:3] = 99", "[0,1,2,3]"),
    qcase(
        "q.path.slice_key_order_diverge",
        "paths_updates",
        "path(.[1:3]) JSON key order: {\"start\",\"end\"} in jq 1.8.1 vs sorted {\"end\",\"start\"} on Lean.Json (#9909)",
        "path(.[1:3])",
        "[0,1,2,3]",
        query_core="diverges",
        cli_jsoncodec="diverges",
        divergence_reason="Lean.Json.obj stores keys in Ord String sorted order ({\"end\":3,\"start\":1}) instead of jq 1.8.1 insertion order ({\"start\":1,\"end\":3}).",
    ),

    # --- recursive_descent (#9848; bounded by defaultValueDepth := 256 and defaultCallFuel := 64) ---
    qcase("q.rec.dotdot_select", "recursive_descent", "Recursive descent .. with select (#9848)", '[.. | select(type == "number")]', '{"a":[1,{"b":2}]}'),
    qcase("q.rec.preorder", "recursive_descent", "Pre-order DFS traversal [..] (#9848)", "[..]", '{"a":[1,2]}'),
    qcase("q.rec.path_dotdot", "recursive_descent", "path(..) enumerates pre-order container/leaf paths (#9848)", "[path(..)]", '{"a":[1,2]}'),
    qcase("q.rec.update_select", "recursive_descent", "(.. | select(...)) |= ... recursive update (#9848)", '(.. | select(type == "number")) |= . + 10', '{"a":[1,{"b":2}],"c":"hi"}'),
    qcase("q.rec.del_select", "recursive_descent", "del(.. | select(. == null)) recursive deletion (#9848)", "del(.. | select(. == null))", '{"a":1,"b":null,"c":[1,null,2]}'),
    qcase("q.rec.recurse_1", "recursive_descent", "recurse(f) linked-structure traversal (#9848)", "[recurse(.next? | select(. != null)) | .v]", '{"v":1,"next":{"v":2,"next":{"v":3}}}'),
    qcase("q.rec.recurse_2", "recursive_descent", "recurse(f; cond) conditional iteration (#9848)", "[recurse(. + 1; . <= 4)]", "1"),
    qcase(
        "q.rec.call_fuel_diverge",
        "recursive_descent",
        "recurse(f; cond) depth > 64 exceeds Lean defaultCallFuel := 64 (diverges from jq 1.8.1)",
        "[recurse(. + 1; . <= 70)] | length",
        "1",
        query_core="diverges",
        divergence_reason="recurse(f)/recurse(f; cond) is bounded by defaultCallFuel := 64 for total evaluation; exceeding fuel returns EvalError.callDepthExceeded.",
    ),
    qcase(
        "q.rec.depth_bound_diverge",
        "recursive_descent",
        ".. container nesting > 256 exceeds Lean defaultValueDepth := 256 (diverges from jq 1.8.1)",
        '[.. | select(type == "number")]',
        "[" * 260 + "42" + "]" * 260,
        query_core="diverges",
        divergence_reason=".. / recurse container DFS is bounded by defaultValueDepth := 256 for total evaluation; deeper leaves are not visited.",
    ),

    # --- interp_formats (#9865; invalid-UTF-8, numeric, and object-order divergences kept separate) ---
    qcase("q.interp.basic", "interp_formats", "String interpolation \\(...) (#9865)", '"x=\\(.a)"', '{"a":7}'),
    qcase("q.interp.nested", "interp_formats", "Nested string interpolation (#9865)", '"a=\\("b=\\(.x)")"', '{"x":3}'),
    qcase("q.interp.multi_output", "interp_formats", "Multi-output string interpolation (#9865)", '["item=\\(.[])"]', "[1,2]"),
    qcase("q.interp.format_uri", "interp_formats", "Format-prefixed interpolation @uri \"...\" (#9865)", '@uri "https://example.com?q=\\(.q)"', '{"q":"a b&c"}'),
    qcase("q.fmt.text_json", "interp_formats", "@text and @json on string (#9865)", "[@text, @json]", '"a\\"b"'),
    qcase("q.fmt.base64", "interp_formats", "@base64 encoding (#9865)", "@base64", '"hi"'),
    qcase("q.fmt.base64_roundtrip", "interp_formats", "UTF-8 @base64 | @base64d round-trip (#9865)", "@base64 | @base64d", '"héllo"'),
    qcase("q.fmt.uri_roundtrip", "interp_formats", "UTF-8 @uri | @urid round-trip (#9865)", "@uri | @urid", '"a b/c?é"'),
    qcase("q.fmt.html", "interp_formats", "@html entity escaping (#9865)", "@html", '"<a & \\"b\\">"'),
    qcase("q.fmt.csv_tsv", "interp_formats", "@csv and @tsv array formatting (#9865)", "[@csv, @tsv]", '["a,b", 1, true, null]'),
    qcase("q.fmt.sh", "interp_formats", "@sh shell quoting (#9865)", "@sh", '["a\'b", "c d"]'),
    qcase(
        "q.fmt.base64d_invalid_utf8_diverge",
        "interp_formats",
        "@base64d on invalid UTF-8 byte 0xFF (strict UTF-8 error in Lean vs U+FFFD in jq 1.8.1)",
        "@base64d",
        '"/w=="',
        query_core="diverges",
        divergence_reason="@base64d uses strict String.fromUTF8? in Formats.Jq instead of jq 1.8.1 U+FFFD replacement.",
    ),
    qcase("q.fmt.urid_invalid_utf8_err", "interp_formats", "@urid rejects invalid UTF-8 %FF with exit 5 (#9865)", "@urid", '"%FF"'),
    qcase(
        "q.fmt.json_obj_order_diverge",
        "interp_formats",
        "@json inherits Lean.Json sorted key order vs jq 1.8.1 insertion order",
        "@json",
        '{"b":1,"a":2}',
        query_core="diverges",
        cli_jsoncodec="diverges",
        divergence_reason="@json on Lean.Json carrier emits Ord String sorted keys instead of jq 1.8.1 insertion order.",
    ),
    qcase(
        "q.fmt.json_num_diverge",
        "interp_formats",
        "@json renders Formats.Jq exact decimal vs jq 1.8.1 IEEE-754 binary64",
        "(0.1 + 0.2) | @json",
        "null",
        query_core="diverges",
        divergence_reason="@json renders Formats.Jq Num exact decimal (\"0.3\") instead of jq 1.8.1 binary64 (\"0.30000000000000004\").",
    ),

    # --- unsupported_query (explicitly deferred in Formats.Jq) ---
    qcase(
        "q.unsup.loc_var",
        "unsupported_query",
        "Source location variable $__loc__",
        "$__loc__",
        "null",
        query_core="unsupported",
        divergence_reason="$__loc__ is explicitly rejected with ParseError.unsupported in Formats.Jq.",
    ),
    qcase(
        "q.unsup.module_decl",
        "unsupported_query",
        "Module declaration module {};",
        "module {}; .",
        "1",
        query_core="unsupported",
        divergence_reason="module/import/include are explicitly rejected with ParseError.unsupported in Formats.Jq.",
    ),
]


CLI_CASES: list[CaseSpec] = [
    # --- cli_argv_options ---
    ccase("cli.opt.version", "cli_argv_options", "-V prints pinned version and exits 0", ["-V"], query_core="n/a"),
    ccase("cli.opt.version_early_exit", "cli_argv_options", "-V exits 0 before later invalid flags", ["-V", "--not-a-real-flag"], query_core="n/a"),
    ccase("cli.opt.unknown_flag", "cli_argv_options", "Unknown long flag exits 2 with usage stderr", ["--not-a-real-flag", "."], "1\n", query_core="n/a"),
    ccase("cli.opt.double_dash", "cli_argv_options", "-- terminates option scanning", ["-c", "--", "."], "42\n"),
    ccase("cli.opt.dash_stdin_file", "cli_argv_options", "'-' input file reads stdin", ["-c", ".", "-"], "42\n"),
    ccase("cli.opt.short_cluster", "cli_argv_options", "Short option cluster -nc", ["-nc", "null"], "", exec_tier="e2e_apps_jq"),
    ccase("cli.opt.indent_invalid", "cli_argv_options", "--indent 8 is out of range and exits 2", ["--indent", "8", "."], "1\n", query_core="n/a"),
    ccase("cli.opt.default_filter_pipes", "cli_argv_options", "Omitted filter on non-TTY pipes defaults to '.'", ["-c"], "123\n"),

    # --- cli_input_modes ---
    ccase("cli.in.multi_json", "cli_input_modes", "Multi-value JSON stream on stdin", ["-c", "."], "1 2\n3\n"),
    ccase("cli.in.null_input", "cli_input_modes", "-n feeds null and ignores stdin", ["-n", "-c", "."], "not json\n"),
    ccase("cli.in.slurp_multi", "cli_input_modes", "-s slurps multiple JSON values into array", ["-s", "-c", "."], "1 2 3\n"),
    ccase("cli.in.slurp_empty", "cli_input_modes", "-s on empty stdin produces []", ["-s", "-c", "."], ""),
    ccase("cli.in.raw_lines", "cli_input_modes", "-R splits lines on LF preserving CR", ["-R", "-c", "."], "a\nb\r\nc"),
    ccase("cli.in.raw_lines_empty", "cli_input_modes", "-R on empty stdin produces 0 values", ["-R", "-c", "."], ""),
    ccase("cli.in.raw_slurp", "cli_input_modes", "-Rs reads entire stdin as one string", ["-R", "-s", "-c", "."], "a\nb\n"),
    ccase("cli.in.raw_slurp_empty", "cli_input_modes", "-Rs on empty stdin produces empty string", ["-R", "-s", "-c", "."], ""),
    ccase("cli.in.parse_error_fatal", "cli_input_modes", "Malformed JSON stdin exits 5", ["-c", "."], "{"),
    ccase("cli.in.parse_error_after_valid", "cli_input_modes", "Valid value emitted before subsequent parse error exits 5", ["-c", "."], "1 {\n"),
    ccase(
        "cli.in.raw_invalid_utf8",
        "cli_input_modes",
        "-R replaces invalid UTF-8 bytes with U+FFFD in jq 1.8.1",
        ["-R", "-c", "."],
        b"\xff\n",
        cli_jsoncodec="diverges",
        exec_tier="e2e_requires_future",
        divergence_reason="JsonCodec uses strict String.fromUTF8? and fails instead of U+FFFD replacement.",
    ),

    # --- cli_output_modes ---
    ccase("cli.out.pretty_default", "cli_output_modes", "Default 2-space pretty output on sorted object", ["."], '{"a":[1,2],"b":{},"c":[]}\n'),
    ccase("cli.out.indent_0", "cli_output_modes", "--indent 0 keeps newlines with 0 spaces", ["--indent", "0", "."], '{"a":[1,2]}\n'),
    ccase("cli.out.indent_4", "cli_output_modes", "--indent 4 uses 4-space indentation", ["--indent", "4", "."], '{"a":[1]}\n'),
    ccase("cli.out.tab", "cli_output_modes", "--tab uses tab indentation", ["--tab", "."], '{"a":[1]}\n'),
    ccase("cli.out.indent_neg1_tab", "cli_output_modes", "--indent -1 selects tab indentation", ["--indent", "-1", "."], '{"a":[1]}\n'),
    ccase("cli.out.indent_last_wins", "cli_output_modes", "Last-wins indentation: --tab -c selects compact", ["--tab", "-c", "."], '{"a":[1]}\n'),
    ccase("cli.out.sort_keys", "cli_output_modes", "-S sorts object keys", ["-S", "-c", "."], '{"b":1,"a":2}\n'),
    ccase(
        "cli.out.preserve_key_order",
        "cli_output_modes",
        "Without -S, jq 1.8.1 preserves input object key order",
        ["-c", "."],
        '{"b":1,"a":2}\n',
        cli_jsoncodec="diverges",
        exec_tier="e2e_requires_future",
        divergence_reason="Lean.Json.obj stores keys in sorted Ord String order regardless of -S.",
    ),
    ccase("cli.out.raw_string", "cli_output_modes", "-r emits unquoted string", ["-r", "."], '"hello\\nworld"\n'),
    ccase("cli.out.raw_non_string", "cli_output_modes", "-r emits JSON for non-strings", ["-r", "."], "42\n"),
    ccase("cli.out.join_output", "cli_output_modes", "-j omits trailing newline", ["-j", "."], '"hi"\n'),
    ccase("cli.out.ascii", "cli_output_modes", "-a escapes non-ASCII and surrogate pairs", ["-a", "-c", "."], '"é😀"\n'),
    ccase("cli.out.raw_ascii", "cli_output_modes", "-r -a emits JSON-quoted ASCII string", ["-r", "-a", "."], '"é"\n'),
    ccase("cli.out.raw_output0_ok", "cli_output_modes", "--raw-output0 terminates outputs with NUL", ["--raw-output0", "."], '"a"\n"b"\n'),
    ccase("cli.out.raw_output0_nul_err", "cli_output_modes", "--raw-output0 rejects string containing NUL (exit 5)", ["--raw-output0", "."], '"a\\u0000b"\n'),

    # --- cli_exit_status ---
    ccase("cli.exit.e_true", "cli_exit_status", "-e exits 0 on truthy output", ["-e", "-c", "."], "true\n"),
    ccase("cli.exit.e_false", "cli_exit_status", "-e exits 1 on false output", ["-e", "-c", "."], "false\n"),
    ccase("cli.exit.e_null", "cli_exit_status", "-e exits 1 on null output", ["-e", "-c", "."], "null\n"),
    ccase("cli.exit.e_zero", "cli_exit_status", "-e exits 0 on 0 (truthy in jq)", ["-e", "-c", "."], "0\n"),
    ccase("cli.exit.e_empty_input", "cli_exit_status", "-e exits 4 on no output (empty stdin)", ["-e", "-c", "."], ""),
    ccase("cli.exit.e_empty_filter", "cli_exit_status", "-e exits 4 on empty filter", ["-e", "-c", "empty"], "true\n", exec_tier="e2e_apps_jq"),
    ccase("cli.exit.e_multi_last_false", "cli_exit_status", "-e tracks last output across multiple inputs (true then false -> 1)", ["-e", "-c", "."], "true\nfalse\n"),
    ccase("cli.exit.e_multi_preserve_truth", "cli_exit_status", "-e preserves prior truthiness when later input yields empty", ["-e", "-c", "select(. > 0)"], "1\n0\n", exec_tier="e2e_apps_jq"),
    ccase("cli.exit.compile_error", "cli_exit_status", "Compile error exits 3 even with -e", ["-e", ". +"], "1\n", exec_tier="e2e_apps_jq"),
    ccase("cli.exit.halt", "cli_exit_status", "halt exits 0 immediately", ["-n", "halt"], "", query_core="unsupported", exec_tier="e2e_requires_future", divergence_reason="halt/halt_error builtins are deferred in Formats.Jq core slice."),
    ccase("cli.exit.halt_error_7", "cli_exit_status", "halt_error(7) exits 7", ["-n", '"stop" | halt_error(7)'], "", query_core="unsupported", exec_tier="e2e_requires_future", divergence_reason="halt/halt_error builtins are deferred in Formats.Jq core slice."),

    # --- cli_bindings_files ---
    ccase("cli.bind.arg_first_wins", "cli_bindings_files", "Duplicate --arg uses first-wins binding", ["-n", "-c", "--arg", "k", "first", "--arg", "k", "second", "$k"], "", exec_tier="e2e_apps_jq"),
    ccase("cli.bind.argjson_invalid", "cli_bindings_files", "Invalid --argjson exits 2", ["-n", "--argjson", "x", "{bad", "$x"], "", exec_tier="e2e_apps_jq"),
    ccase("cli.bind.rawfile", "cli_bindings_files", "--rawfile binds file contents as string", ["-n", "-c", "--rawfile", "txt", "note.txt", "$txt"], "", files={"note.txt": "line1\nline2\n"}, exec_tier="e2e_apps_jq"),
    ccase("cli.bind.slurpfile", "cli_bindings_files", "--slurpfile binds array of JSON values from file", ["-n", "-c", "--slurpfile", "xs", "nums.json", "$xs"], "", files={"nums.json": "1\n2\n3\n"}, exec_tier="e2e_apps_jq"),
    ccase("cli.bind.args_positional", "cli_bindings_files", "--args populates $ARGS.positional with strings", ["-n", "-c", "$ARGS.positional", "--args", "a", "b"], "", exec_tier="e2e_apps_jq"),
    ccase("cli.bind.jsonargs_positional", "cli_bindings_files", "--jsonargs populates $ARGS.positional with JSON values", ["-n", "-c", "$ARGS.positional", "--jsonargs", "1", "true"], "", exec_tier="e2e_apps_jq"),
    ccase("cli.file.from_file", "cli_bindings_files", "-f loads filter from file", ["-c", "-f", "prog.jq"], "41\n", files={"prog.jq": ". + 1\n"}, exec_tier="e2e_apps_jq"),
    ccase("cli.file.multi_input", "cli_bindings_files", "Multiple input files read in order", ["-c", ".", "a.json", "b.json"], "", files={"a.json": "1\n", "b.json": "2\n"}),
    ccase("cli.file.missing", "cli_bindings_files", "Missing input file exits 2", ["-c", ".", "does-not-exist.json"], ""),

    # --- cli_seq_rfc7464 ---
    ccase("cli.seq.valid", "cli_seq_rfc7464", "--seq parses RS-delimited values and prefixes RS on output", ["--seq", "-c", "."], b"\x1e1\n\x1e2\n"),
    ccase("cli.seq.abandon_prefix", "cli_seq_rfc7464", "--seq abandons text before first RS", ["--seq", "-c", "."], b"junk\x1e42\n"),
    ccase("cli.seq.recovery", "cli_seq_rfc7464", "--seq recovers from malformed record with warning and exit 0", ["--seq", "-c", "."], b"\x1e{bad\n\x1e99\n"),
    ccase("cli.seq.truncated_prim", "cli_seq_rfc7464", "--seq flags top-level primitive without trailing whitespace", ["--seq", "-c", "."], b"\x1e123"),
    ccase("cli.seq.slurp_recovery", "cli_seq_rfc7464", "--seq -s slurps valid records while warning on bad record", ["--seq", "-s", "-c", "."], b"\x1e{bad\n\x1e1\n\x1e2\n"),

    # --- cli_stream_pull (input/inputs via Apps.Jq #9944 / Formats.Jq.Stream #9930 + --stream #9679) ---
    ccase(
        "cli.stream.n_inputs",
        "cli_stream_pull",
        "-n inputs pulls remaining JSON values (#9930/#9944)",
        ["-n", "-c", "inputs"],
        "1 2 3\n",
        query_core="claimed",
        exec_tier="codec_stream_identity",
    ),
    ccase(
        "cli.stream.n_raw_inputs",
        "cli_stream_pull",
        "-n -R inputs pulls raw lines via pullMode (#9930/#9944)",
        ["-n", "-R", "-c", "inputs"],
        "x\ny\n",
        query_core="claimed",
        exec_tier="codec_stream_identity",
    ),
    ccase(
        "cli.stream.n_input_eof",
        "cli_stream_pull",
        "-n input on empty stdin raises runtime error exit 5 (#9930/#9944)",
        ["-n", "-c", "input"],
        "",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.n_try_input_eof",
        "cli_stream_pull",
        "-n try input catch . yields \"break\" on EOF (#9930/#9944)",
        ["-n", "-c", "try input catch ."],
        "",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.n_inputs_array",
        "cli_stream_pull",
        "-n [inputs] collects all pulled JSON values (#9930/#9944)",
        ["-n", "-c", "[inputs]"],
        "1 2 3\n",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.n_input_comma",
        "cli_stream_pull",
        "-n input, input shares cursor sequentially across comma (#9930/#9944)",
        ["-n", "-c", "input, input"],
        "10 20 30\n",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.n_rs_inputs",
        "cli_stream_pull",
        "-n -Rs [inputs] pulls entire raw stdin as one string (#9930/#9944)",
        ["-n", "-R", "-s", "-c", "[inputs]"],
        "a\nb\n",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.n_slurp_inputs",
        "cli_stream_pull",
        "-n -s [inputs] pulls slurped JSON array (#9930/#9944)",
        ["-n", "-s", "-c", "[inputs]"],
        "1 2\n",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.n_unpulled_bad_json",
        "cli_stream_pull",
        "-n ignores malformed stdin JSON if input/inputs is not called (#9930/#9944)",
        ["-n", "-c", "42"],
        "{bad\n",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.top_level_pair_even",
        "cli_stream_pull",
        "Non-(-n) [., input] pairs top-level values with pulled inputs (#9930/#9944)",
        ["-c", "[., input]"],
        "1 2 3 4\n",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.top_level_pair_odd_eof",
        "cli_stream_pull",
        "Non-(-n) [., input] emits first pair then exits 5 on odd-count EOF (#9930/#9944)",
        ["-c", "[., input]"],
        "1 2 3\n",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.n_inputs_parse_err",
        "cli_stream_pull",
        "-n inputs emits ordered valid prefix before parse error exit 5 (#9930/#9944)",
        ["-n", "-c", "inputs"],
        "1 2 {\n",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.n_inputs_lazy_break",
        "cli_stream_pull",
        "Lazy inputs | ... with label/break leaves remaining values in shared cursor (#9930/#9944)",
        ["-n", "-c", "[label $out | inputs | if . == 2 then break $out else . end], input"],
        "1 2 3\n",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.n_multifile_inputs",
        "cli_stream_pull",
        "-n [inputs] pulls across multiple files in order (#9930/#9944)",
        ["-n", "-c", "[inputs]", "a.json", "b.json"],
        "",
        files={"a.json": "1\n", "b.json": "2 3\n"},
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.n_plain_missing_file",
        "cli_stream_pull",
        "Plain-filter -n ignores missing file without opening it (#9968 regression)",
        ["-n", "-c", "42", "does-not-exist.json"],
        "",
        query_core="claimed",
        exec_tier="e2e_apps_jq",
    ),
    ccase(
        "cli.stream.n_dead_input_missing_file_diverge",
        "cli_stream_pull",
        "-n with dead-branch input mention and missing file: exit 0 in jq 1.8.1 vs conservative mayPullStream exit 2 in Apps.Jq (#9968)",
        ["-n", "-c", "if false then input else 42 end", "does-not-exist.json"],
        "",
        query_core="claimed",
        cli_jsoncodec="diverges",
        exec_tier="e2e_requires_future",
        divergence_reason="Apps.Jq mayPullStream is conservatively syntactic, so a dead-branch input/inputs mention under -n still eagerly opens input files (exit 2).",
    ),
    ccase(
        "cli.stream.n_first_inputs_eager_diverge",
        "cli_stream_pull",
        "-n first(inputs) before parse error: lazy 1 in jq 1.8.1 vs eager exit 5 in Formats.Jq.Stream (#9930)",
        ["-n", "-c", "first(inputs)"],
        "1 {\n",
        query_core="diverges",
        exec_tier="e2e_requires_future",
        divergence_reason="Formats.Jq.Stream pulls inputs eagerly inside non-piped subexpressions like first(inputs), hitting the subsequent parse error instead of stopping after the first item.",
    ),
    ccase(
        "cli.stream.json_stream",
        "cli_stream_pull",
        "--stream emits [path, leaf] and [path] events (JsonCodec #9679)",
        ["--stream", "-c", "."],
        '{"a":[1,2]}\n',
        exec_tier="codec_identity",
    ),
    ccase(
        "cli.stream.source_order_and_dups",
        "cli_stream_pull",
        "--stream preserves source key order and duplicate keys (JsonCodec #9679)",
        ["--stream", "-c", "."],
        '{"b":1,"a":2,"a":3}\n',
        exec_tier="codec_identity",
    ),
    ccase(
        "cli.stream.partial_before_err",
        "cli_stream_pull",
        "--stream emits partial prefix events before parse error exit 5 (JsonCodec #9679)",
        ["--stream", "-c", "."],
        "[1,bad]\n",
        exec_tier="codec_identity",
    ),
    ccase(
        "cli.stream.stream_errors",
        "cli_stream_pull",
        "--stream-errors emits [errMsg, path] events and exits 0 (JsonCodec #9679)",
        ["--stream-errors", "-c", "."],
        "[1,bad]\n",
        exec_tier="codec_identity",
        stdout_compare="stream_errors_shape",
    ),
    ccase(
        "cli.stream.slurp",
        "cli_stream_pull",
        "--stream -s slurps streaming events into one array (JsonCodec #9679)",
        ["--stream", "-s", "-c", "."],
        "[1,2]\n",
        exec_tier="codec_identity",
    ),
    ccase(
        "cli.stream.seq",
        "cli_stream_pull",
        "--stream --seq resynchronizes streaming events across RS records (JsonCodec #9679)",
        ["--stream", "--seq", "-c", "."],
        b"\x1e[1,2]\n",
        exec_tier="codec_identity",
    ),
    ccase(
        "cli.stream.raw_overrides_stream",
        "cli_stream_pull",
        "-R overrides --stream in jq 1.8.1",
        ["-R", "--stream", "-c", "."],
        "hello\n",
        exec_tier="codec_identity",
    ),

    # --- cli_color_env ---
    ccase("cli.color.mono", "cli_color_env", "-M disables ANSI escapes", ["-M", "-c", "."], '{"a":1}\n'),
    ccase(
        "cli.color.force_ansi",
        "cli_color_env",
        "-C forces ANSI color escapes",
        ["-C", "-c", "."],
        '{"a":1}\n',
        cli_jsoncodec="unsupported",
        exec_tier="e2e_requires_future",
        divergence_reason="ANSI color escapes are not emitted by JsonCodec.",
    ),
    ccase("cli.color.m_overrides_c", "cli_color_env", "-M overrides -C", ["-C", "-M", "-c", "."], '{"a":1}\n'),
    ccase(
        "cli.color.c_overrides_no_color",
        "cli_color_env",
        "-C overrides non-empty NO_COLOR",
        ["-C", "-c", "."],
        '{"a":1}\n',
        env={"NO_COLOR": "1"},
        cli_jsoncodec="unsupported",
        exec_tier="e2e_requires_future",
        divergence_reason="ANSI color escapes are not emitted by JsonCodec.",
    ),
    ccase(
        "cli.color.invalid_jq_colors",
        "cli_color_env",
        "Invalid JQ_COLORS emits non-fatal warning on stderr and exits 0",
        ["-M", "-c", "."],
        "1\n",
        env={"JQ_COLORS": "bad"},
        cli_spec="parameterized",
        cli_jsoncodec="parameterized",
        exec_tier="e2e_requires_future",
        divergence_reason="QueryEngine.validateJqColors defaults to fun _ => true; custom validator needed for stderr warning.",
    ),
]


ALL_CASES: list[CaseSpec] = QUERY_CASES + CLI_CASES
