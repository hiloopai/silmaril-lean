#!/usr/bin/env python3
"""Stitched conditional output against independently specialized modules.

Usage: stitch.py WAX WASM_TOOLS CANDIDATE

For each fixture in `tests/wax-full/text/cond/owner/` (all of whose conditions are
boolean variables) this compares, for every full assignment `rho` of its variables:

- `R_D`: the reference `WAX` (release v0.3.0) compiled with `-D rho`, plain WAT;
- `R_S`: the reference's guarded Wax WAT (no `-D`) with every `(@if …)` resolved under
  `rho` by `resolve` below, and Wax's type aliases expanded (`expand_aliases`), as
  `--desugar` does;
- `C_D` and `C_S`: the same for `CANDIDATE`.

Each text is normalized by `WASM_TOOLS parse`, `validate --features all` and `print`, so
folding and layout do not count; instructions, types and field order do. A
normalization failure is a failure, never a difference.

Every invocation goes through `invoke`. It clears the output path first, requires a
success to write a new output, and fails on a signal. It requires the candidate's
documented contract: exit 0, or exit 1 with exactly one `unsupported (…)` / `error: …`
line on standard error and nothing on standard output. It requires the reference to
exit 0 or 128. Commutation is checked per fixture and assignment: an observation, not a
claim about Wax in general.

Checks, each failing the run:
1. **Verdicts.** Without `-D`, the candidate accepts where the reference accepts and
   rejects where it rejects. The exceptions are fixtures in `EXPECT_UNSUPPORTED`, where
   the reference must accept and the candidate must exit with exactly the listed
   `unsupported` line. Another failure, a crash or an acceptance fails the run, so a
   fixture that becomes supported must leave the list and meet check 3.
   `EXPECT_GAP` lists the differential gaps the other way: the reference rejects and the
   candidate must exit with exactly the listed `unsupported` line.
2. **Per configuration.** With `-D rho`, the verdicts agree, and `C_D == R_D`.
3. **Stitched selection.** Where both accept without `-D`, `C_S == R_S` for every
   `rho`. Passing target validation alone does not show this: a stitched module can
   validate in every configuration with a different branch's declaration selected.
4. **Commutation of the reference.** `R_S == R_D`, except for the pairs listed in
   `REFERENCE_NONCOMMUTING` with the reason upstream's stitched output differs from its
   own specialized compile. A listed pair that commutes is stale and fails too.
   Without `-D` the reference must accept every fixture outside `EXPECT_GAP`, and a `-D`
   configuration both reject must be pinned in `EXPECT_BOTH_REJECT`.
5. **Unresolved output.** Where both accept without `-D`, the candidate's Wax WAT has
   the reference's (`--unfold`) token sequence, in order, comments and layout dropped,
   unless pinned in `UNRESOLVED_TOKEN_EXCEPTIONS`. A dead branch appears in no resolved
   configuration, so only this check sees it.
6. **Configuration forms** (`FORM_REJECTED`): without `-D`, both reject in `-f wat`,
   `--desugar` and `-f wasm` with the configuration-form diagnostic (a field position,
   or a conditional alias's literal or cast; the candidate's exact line); under every
   assignment both accept with the same `-D` output.
7. **Resource limits** (`LIMITS`): the reference accepts, with its truncation warning
   exactly where expected; the candidate gives exactly its resource-exit line, or, for
   the 13-input conjunction, accepts with the reference's stitched output.
"""
from concurrent.futures import ThreadPoolExecutor
import itertools
import os
import re
import subprocess
import sys
import tempfile

DIR = "tests/wax-full/text/cond/owner/"

# fixture -> its boolean variables
FIXTURES = {
    "height.wax": ["a"],
    "siblings.wax": ["p"],
    "separate.wax": ["p"],
    "inconsistent.wax": ["p"],
    "inner.wax": ["p", "q"],
    "subtype.wax": ["p"],
    "interchangeable.wax": ["a"],
    "reorder.wax": ["a", "b"],
    "segments.wax": ["p"],
    "fn_sig.wax": ["p"],
    "glob.wax": ["p"],
    "alias_narrow.wax": ["portable_int"],
    "ty2.wax": ["p"],
    "imp.wax": ["p"],
    "import_branch.wax": ["p"],
    "dead_nested.wax": ["p", "q"],
    "global_import.wax": ["p"],
    "global_select.wax": ["p"],
    "global_inferred.wax": ["p"],
    "height_consume.wax": ["a"],
    "height_later.wax": ["a"],
    "height_nested.wax": ["a", "b"],
    "primary_then.wax": ["p"],
    "stack_consumer.wax": ["a"],
    "stack_eqtype.wax": ["a"],
    "init_complement.wax": ["a"],
    "init_correlated.wax": ["a"],
    "stack_samevalues.wax": ["a"],
    "stack_nested_owner.wax": ["a", "b"],
    "stack_eqtype_consume.wax": ["a"],
    "replay_globals.wax": ["p"],
    "replay_globals_inferred.wax": ["p"],
    "replay_import.wax": ["p"],
    "later_global_guarded.wax": ["p"],
    "later_global_inferred_guarded.wax": ["p"],
    "later_global_same_name.wax": ["p"],
    "later_global_differing_types.wax": ["p"],
    # Upstream's `test/cram-tests/cond-field-position.t/same.wax` (ocsigen/wax a7cd5b17),
    # verbatim: the field `f` at the same position in both branches' struct types, so
    # the access outside the conditional converts.
    "field_position_same.wax": ["p"],
    # Upstream's `test/cram-tests/type-alias.t/literal-same.wax` and `cast-branches.wax`
    # (ocsigen/wax a7cd5b17), verbatim: a literal of an alias that is `i32` in both
    # branches, and casts to a conditional alias inside the branches only, so neither has
    # two forms.
    "alias_literal_same.wax": ["p"],
    "alias_cast_branches.wax": ["p"],
    # Synthesized function types reuse a declared type (upstream's `make_type_remap`):
    # upstream's `test/cram-tests/type-alias.t/reuse-func.wax`, verbatim (the global's type
    # is `$<func:get>`: `word` is conditional, so `fn() -> word` matches nothing); a type
    # declared in the same branch (reused); a top-level type, referenced inside a branch
    # (reused); two branch types of one shape (the first is reused inside a branch).
    "reuse_func.wax": ["p"],
    "reuse_branch_local.wax": ["p"],
    "reuse_top_in_branch.wax": ["p"],
    "reuse_branch_first.wax": ["p"],
    "reuse_same_name.wax": ["p"],
    # Same-name functions in disjoint branches: `<func:get>` resolves with the function the
    # scope's owner run sees (`Lower.Reuse.visibleSigs`): referred to in a nested branch
    # that declares none (`nested`), in an inner branch of the declaring one (`inner`),
    # with a parameter in one branch, so only the other reuses (`param`); a top-level
    # function referred to in a branch (`visible_top`); an imported function in one branch
    # and a defined one in the other (`import`).
    "reuse_same_name_nested.wax": ["p", "q"],
    "reuse_same_name_inner.wax": ["p", "q"],
    "reuse_same_name_param.wax": ["p"],
    "reuse_visible_top.wax": ["p"],
    "reuse_same_name_import.wax": ["p"],
    "reuse_same_name_named.wax": ["p"],
    # A named type in one arm and an inline signature in the other: each function name's
    # reference type is the declaration the scope's run sees (`FieldCtx.cfgOf`): in either
    # order, imported or defined, named in both arms, from a nested branch, and through
    # owner replay (calls in a statement-level conditional per run).
    "reuse_named_reversed.wax": ["p"],
    "reuse_named_import.wax": ["p"],
    "reuse_named_import_inline.wax": ["p"],
    "reuse_named_both.wax": ["p"],
    "reuse_named_nested.wax": ["p", "q"],
    "reuse_named_replay.wax": ["p"],
    "reuse_named_replay_global.wax": ["p"],
    # Statement-level sides lowered with their owner run's synthesized-type remap
    # (`TypeInfo.sideRemap`): the arms reversed (already right on main: a control), inline
    # signatures in both arms, and nested
    # statement conditionals with per-side owners.
    "reuse_replay_global_reversed.wax": ["p"],
    "reuse_replay_global_inline.wax": ["p"],
    "reuse_replay_global_nested.wax": ["p", "q"],
    "reuse_replay_global_noreuse.wax": ["p"],
    # Structurally identical, distinct nominal function types (`ti`, `tj`, both
    # `fn() -> i32`) selected in disjoint arms: each arm keeps its own name, not just the
    # signature (on main the else arm took `ti`, valid but not upstream's).
    "reuse_named_nominal.wax": ["p"],
    "reuse_named_nominal_swapped.wax": ["p"],
    # Generated type declarations in the owner-run parity (`Provenance.checkGenerated`):
    # checked as the union of the runs' references, in hash order: nested branches with
    # five generated types (`order_nested`), and a definition referring to a top-level
    # alias (`alias`). A definition referring to a type declared per arm is not checked
    # (fails closed); the isolated guard accepts it, as before (`conditional_ref`).
    "gen_order_nested.wax": ["p", "q"],
    "gen_alias.wax": ["p"],
    "gen_conditional_ref.wax": ["p"],
    "gen_conflict.wax": ["p"],
    "reuse_same_name_outside.wax": ["p"],
    "reuse_same_name_extra.wax": ["p"],
}

# fixture -> why the candidate's unresolved Wax WAT may differ from the reference's
# (`--unfold`) in its token sequence. Empty: every fixture both accept without `-D` has
# the reference's tokens, in order; a difference fails unless it is pinned here.
UNRESOLVED_TOKEN_EXCEPTIONS = {
}

# fixture -> the candidate's exact diagnostic line without `-D` (the reference accepts).
EXPECT_UNSUPPORTED = {
}

# fixture -> the candidate's exact diagnostic line without `-D`, where the reference
# rejects: differential gaps. Every configuration type-checks on its own; upstream's
# rejection comes from its stitched output, and the candidate's combined output is not
# known to be the same stitching, so it does not reject.
EXPECT_GAP = {
    # One generated name, two definitions: `mk(a: i32)` and `mk(a: i64)` in disjoint arms,
    # each used as a value, so `<func:mk>` would be declared once for two signatures.
    # Upstream rejects its own stitched output; here the per-run validation refuses it
    # (unsupported) before the generated-declaration check would refuse the conflict.
    "gen_conflict.wax": (
        "unsupported (module): the combined output is invalid in a configuration (in a "
        "configuration of the conditionals: type mismatch) after each configuration "
        "type-checked on its own, with upstream's owner plan; only configurations typed "
        "on their own reject, so this is not decided (module lane)"),
    # Same-name inline functions in disjoint branches (`i32` and `i64` results), used
    # outside both (`const f = get`, typed in the primary run), and used inside each with
    # no declared type to reuse (one extra `<func:get>` type for two signatures): upstream
    # rejects its own stitched output in both.
    "reuse_same_name_outside.wax": (
        "unsupported (module): the combined output is invalid in a configuration (in a "
        "configuration of the conditionals: type mismatch) after each configuration "
        "type-checked on its own, with upstream's owner plan; only configurations typed on "
        "their own reject, so this is not decided (module lane)"),
    "reuse_same_name_extra.wax": (
        "unsupported (module): the combined output is invalid in a configuration (in a "
        "configuration of the conditionals: type mismatch) after each configuration "
        "type-checked on its own, with upstream's owner plan; only configurations typed on "
        "their own reject, so this is not decided (module lane)"),
    "fn_sig.wax": (
        'unsupported (module): the combined output is invalid in a configuration (in a configuration '
        'of the conditionals: function 1: type mismatch) after each configuration type-checked on its '
        "own, with upstream's owner plan; only configurations typed on their own reject, so this is "
        'not decided (module lane)'),
    "glob.wax": (
        'unsupported (module): the combined output is invalid in a configuration (in a configuration '
        'of the conditionals: function 0: type mismatch) after each configuration type-checked on its '
        "own, with upstream's owner plan; only configurations typed on their own reject, so this is "
        'not decided (module lane)'),
}

# fixture -> (its variables, a substring of the reference's error, the candidate's exact
# line): sources both compilers reject, without `-D` and under every assignment. Pinned
# here: a statement-level conditional cannot reach a global initializer, so owner replay
# (function bodies only) never applies to one. Bare `#[if]` there does not parse in
# either compiler, and a block that holds one is not a constant expression.
REJECTED = {
    "global_init_bare.wax": (["p"], "Expecting 'import' or an identifier.",
                             "error: 84-86: Expecting an attribute name."),
    "global_init_block.wax": (["p"], "Only constant expressions are allowed here.",
                              "error: 0-53: Only constant expressions are allowed here."),
    "global_init_branch.wax": (["p", "q"], "Expecting 'import' or an identifier.",
                               "error: 58-60: Expecting an attribute name."),
    # Error precedence: every non-function field's roots (initializers, offsets, items)
    # are typed before any function body, as upstream types rank-0 roots first. Each
    # source has a function body error first in source order, then a field-root error;
    # both compilers report the field root's.
    "precedence_roots_1.wax": ([], "The variable 'x' is not bound.", "error: 53-54: unbound variable `x`"),
    "precedence_roots_2.wax": ([], "This expression has type 'float' but is expected to have type 'i32'.",
                               "error: 38-41: type mismatch"),
    "precedence_roots_3.wax": ([], "This expression has type 'float' but is expected to have type 'i32'.",
                               "error: 15-18: type mismatch"),
    "precedence_roots_4.wax": ([], "The variable 'y' is not bound.", "error: 63-64: unbound variable `y`"),
    "precedence_roots_5.wax": ([], "This expression has type 'float' but is expected to have type 'i32'.",
                               "error: 65-68: type mismatch"),
}


# fixture -> (its variables, a substring of the reference's error, the candidate's exact
# line): sources both compilers reject without `-D`, in `-f wat`, `--desugar` and
# `-f wasm` alike, with the same diagnostic, before the refusal to emit open
# conditionals; and both accept under every assignment, with the same `-D` output. A
# construct has a different form in different configurations (upstream's
# configuration-form check, `report_configuration_forms`): a struct field access, or a
# literal or cast typed by a conditional alias.
FORM_REJECTED = {
    # Upstream's `test/cram-tests/cond-field-position.t/moved.wax` (ocsigen/wax a7cd5b17),
    # verbatim: `make()` returns an `s1` under `p` and an `s2` otherwise, where `f` is at
    # another position; `make().f` (bytes 243-251, upstream's 17:12) has no single form.
    "field_position_moved.wax": (
        ["p"],
        "The field 'f' is at a different position in the struct types this value has",
        "error: 243-251: The field `f` is at a different position in the struct types this "
        "value has under different conditional annotations, so this access has no single "
        "WebAssembly form."),
    # Upstream's `test/cram-tests/type-alias.t` (ocsigen/wax a7cd5b17), verbatim: a literal
    # or a cast typed by a value alias defined differently under a conditional annotation
    # (`Literal_form`, `Cast_form`).
    # `x as n` (11:12): `n` is `&?eq` under `p`, `&?any` otherwise.
    "alias_cast.wax": (
        ['p'],
        "This cast to the type alias 'n' has no single WebAssembly form",
        "error: 107-113: This cast to the type alias `n` has no single WebAssembly form: "
        "the alias stands for different types under a conditional annotation."),
    # `-1` (11:12), reported whole: `n` is `i64` or `i32`.
    "alias_negative.wax": (
        ['p'],
        "This literal takes the type of the type alias 'n' and has no single WebAssembly form",
        "error: 91-93: This literal takes the type of the type alias `n` and has no single "
        "WebAssembly form: the alias stands for different types under a conditional "
        "annotation."),
    # `null` (11:12): `n` is `&?eq` or `&?extern`.
    "alias_null.wax": (
        ['p'],
        "This literal takes the type of the type alias 'n' and has no single WebAssembly form",
        "error: 97-101: This literal takes the type of the type alias `n` and has no single "
        "WebAssembly form: the alias stands for different types under a conditional "
        "annotation."),
    # `0` (11:16) in `let x: n = 0`.
    "alias_literal.wax": (
        ['p'],
        "This literal takes the type of the type alias 'n' and has no single WebAssembly form",
        "error: 103-104: This literal takes the type of the type alias `n` and has no single "
        "WebAssembly form: the alias stands for different types under a conditional "
        "annotation."),
    # `2.5` (16:16) inside `#[if(q)]`'s else: `n` is `f64` or `f32`.
    "alias_literal_nested.wax": (
        ['p', 'q'],
        "This literal takes the type of the type alias 'n' and has no single WebAssembly form",
        "error: 138-141: This literal takes the type of the type alias `n` and has no single "
        "WebAssembly form: the alias stands for different types under a conditional "
        "annotation."),
}


def check_form_rejected(wax, wasm_tools, cand, fail):
    for fx, (vars_, ref_text, cand_line) in FORM_REJECTED.items():
        path = DIR + fx
        with tempfile.TemporaryDirectory() as d:
            for mode in (["-f", "wat"], ["-f", "wat", "--desugar"], ["-f", "wasm"]):
                key = " ".join(mode)
                try:
                    r = invoke("reference", wax, path, mode, d, "rw", False)
                    c = invoke("candidate", cand, path, mode, d, "cw", True)
                except Failure as e:
                    fail(f"{fx} [{key}]: {e}")
                    continue
                if r.kind != "reject" or ref_text not in " ".join(r.stderr.split()):
                    fail(f"{fx} [{key}]: expected the reference to reject with {ref_text!r}")
                elif c.kind != "reject" or c.line != cand_line:
                    fail(f"{fx} [{key}]: expected exactly {cand_line!r}, got {c.kind}: {c.line!r}")
                else:
                    print(f"{fx} [{key}]: both reject with the configuration-form error (pinned)")
            for bits in itertools.product([False, True], repeat=len(vars_)):
                defs = [x for v, b in zip(vars_, bits) for x in ("-D", f"{v}={'true' if b else 'false'}")]
                key = ",".join(f"{v}={int(b)}" for v, b in zip(vars_, bits))
                try:
                    rd = invoke("reference", wax, path, [*defs, "-f", "wat", "--desugar"], d, "rd", False)
                    cd = invoke("candidate", cand, path, [*defs, "-f", "wat", "--desugar"], d, "cd", True)
                    if rd.kind != "accept" or cd.kind != "accept":
                        fail(f"{fx} [{key}]: expected both to accept, got reference {rd.kind}, "
                             f"candidate {cd.kind} ({cd.line})")
                    elif normalize(wasm_tools, rd.text, d, f"{fx} [{key}] reference -D") != \
                            normalize(wasm_tools, cd.text, d, f"{fx} [{key}] candidate -D"):
                        fail(f"{fx} [{key}]: candidate -D output differs from the reference's")
                    else:
                        print(f"{fx} [{key}]: both accept; -D outputs agree")
                except Failure as e:
                    fail(f"{fx} [{key}]: {e}")


def check_rejected(wax, cand, fail):
    for fx, (vars_, ref_text, cand_line) in REJECTED.items():
        path = DIR + fx
        with tempfile.TemporaryDirectory() as d:
            for bits in [None] + list(itertools.product([False, True], repeat=len(vars_))):
                defs = [] if bits is None else \
                    [x for v, b in zip(vars_, bits) for x in ("-D", f"{v}={'true' if b else 'false'}")]
                key = "no -D" if bits is None else ",".join(f"{v}={int(b)}" for v, b in zip(vars_, bits))
                try:
                    r = invoke("reference", wax, path, [*defs, "-f", "wat", "--unfold"], d, "rw", False)
                    c = invoke("candidate", cand, path, [*defs, "-f", "wat"], d, "cw", True)
                except Failure as e:
                    fail(f"{fx} [{key}]: {e}")
                    continue
                if r.kind != "reject" or ref_text not in r.stderr:
                    fail(f"{fx} [{key}]: expected the reference to reject with {ref_text!r}")
                elif c.kind != "reject" or c.line != cand_line:
                    fail(f"{fx} [{key}]: expected exactly {cand_line!r}, got {c.kind}: {c.line!r}")
                else:
                    print(f"{fx} [{key}]: both reject (pinned)")


# (fixture, rho as "v=0,w=1") -> why both compilers reject that `-D` configuration. Any
# other pair of rejections fails the run, so a supported fixture cannot silently turn
# into one.
EXPECT_BOTH_REJECT = {
}

# (fixture, rho as "v=0,w=1") -> why the reference's stitched output, resolved under rho,
# differs from its own `-D rho` compile.
REFERENCE_NONCOMMUTING = {
    # (reason, text the reference's resolved stitched output must contain, text its `-D`
    # compile must contain): the difference itself is pinned, not only its presence.
    ("primary_then.wax", "p=0"): (
        "the primary run (then-first) types `f`'s `y` as `anyref`; the `-D p=false` compile "
        "types it as `eqref`",
        "(local $y anyref)", "(local $y eqref)"),
    ("field_position_same.wax", "p=0"): (
        "`get` is outside the conditional, typed in the primary run (`make` returns `s1`), "
        "so the stitched access is `struct.get $s1 $f`; the `-D p=false` compile reads it "
        "from `s2`. Both are valid: `f` is at the same position",
        "struct.get $s1 $f", "struct.get $s2 $f"),
    ("reuse_branch_first.wax", "p=1"): (
        "inside the branch, the first of two types of one shape is reused (`$a`); the "
        "`-D p` compile splices the branch into the top level, where the last is (`$b`)",
        "(ref $a)", "(ref $b)"),
    ("reuse_same_name_param.wax", "p=0"): (
        "the `p` branch's `get` has a parameter, so its `<func:get>` is an extra type, "
        "emitted at the top level of the stitched output; the `-D p=false` compile has no "
        "such reference",
        "(type $<func:get> (;1;) (func (param $x i32) (result i32)))",
        "(global $f (;0;) (ref $tl) ref.func $get)"),
    ("reuse_replay_global_noreuse.wax", "p=1"): (
        "the else run's `<func:get>` (no declared `fn() -> i64` to reuse) is an extra type, "
        "emitted at the top level of the stitched output; the `-D p` compile has no such "
        "reference",
        "(type $<func:get> (;1;) (func (result i64)))", "(type (;1;) (func))"),
    ("gen_order_nested.wax", "p=0,q=0"): (
        "upstream emits every generated type once, unguarded, at the end of the stitched "
        "output, so it carries types this configuration does not refer to; its `-D` "
        "compile does not",
        "(type $<func:c> (;1;) (func (param $x f32) (result f32)))",
        "(type $<func:d> (;0;) (func (param $x f64) (result f64)))"),
    ("gen_order_nested.wax", "p=0,q=1"): (
        "upstream emits every generated type once, unguarded, at the end of the stitched "
        "output, so it carries types this configuration does not refer to; its `-D` "
        "compile does not",
        "(type $<func:c> (;1;) (func (param $x f32) (result f32)))",
        "(type $<func:d> (;0;) (func (param $x f64) (result f64)))"),
    ("gen_order_nested.wax", "p=1,q=0"): (
        "upstream emits every generated type once, unguarded, at the end of the stitched "
        "output, so it carries types this configuration does not refer to; its `-D` "
        "compile does not",
        "(type $<func:c> (;1;) (func (param $x f32) (result f32)))",
        "(type $<func:d> (;0;) (func (param $x f64) (result f64)))"),
    ("gen_order_nested.wax", "p=1,q=1"): (
        "upstream emits every generated type once, unguarded, at the end of the stitched "
        "output, so it carries types this configuration does not refer to; its `-D` "
        "compile does not",
        "(type $<func:e> (;3;) (func (param $x i32) (param $y i32) (result i32)))",
        "(type $<func:d> (;0;) (func (param $x f64) (result f64)))"),
    ("gen_alias.wax", "p=0"): (
        "upstream emits every generated type once, unguarded, at the end of the stitched "
        "output, so it carries types this configuration does not refer to; its `-D` "
        "compile does not",
        "(type $<func:mk> (;0;) (func (param $a i32) (result i32)))",
        "(type $<func:nk> (;0;) (func (param $a i64) (result i64)))"),
    ("gen_alias.wax", "p=1"): (
        "upstream emits every generated type once, unguarded, at the end of the stitched "
        "output, so it carries types this configuration does not refer to; its `-D` "
        "compile does not",
        "(type $<func:nk> (;1;) (func (param $a i64) (result i64)))",
        "(type $<func:mk> (;0;) (func (param $a i32) (result i32)))"),
}


def run(*args, stdin=None, env=None):
    return subprocess.run(args, capture_output=True, text=True, input=stdin, env=env)


def strip_comments(text):
    return "\n".join(l for l in text.splitlines() if not l.lstrip().startswith(";;"))


TOKEN = re.compile(r'\s+|;;[^\n]*|\(|\)|"(?:[^"\\]|\\.)*"|[^\s()";]+')


def scan(text):
    """Every token of `text`, comments and whitespace included, consuming the whole input:
    a character no token matches (a bare `;`, say) raises `Failure` instead of being
    skipped. Fixture-scoped: line comments (`;;`), strings, parentheses and atoms only;
    block comments `(; … ;)` are not supported and fail here."""
    out, pos = [], 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m or not m.group(0):
            raise Failure(f"unscannable output at offset {pos}: {text[pos:pos + 20]!r}")
        out.append(m.group(0))
        pos = m.end()
    return out


def parse(text):
    """S-expressions: lists for parenthesized nodes, strings for atoms."""
    stack = [[]]
    for t in scan(text):
        if t.isspace() or t.startswith(";;"):
            continue
        if t == "(":
            stack.append([])
        elif t == ")":
            if len(stack) == 1:
                raise Failure("unbalanced parentheses in a compiler's output")
            node = stack.pop()
            stack[-1].append(node)
        else:
            stack[-1].append(t)
    if len(stack) != 1:
        raise Failure("unbalanced parentheses in a compiler's output")
    return stack[0]


def tokens(text):
    """The token sequence of a WAT text, comments and layout dropped, order kept; the
    whole text must scan (`scan`)."""
    return [t for t in scan(text) if not t.isspace() and not t.startswith(";;")]


def cond_value(c, rho):
    if isinstance(c, str):
        if not c.startswith("$") or c[1:] not in rho:
            raise Failure(f"condition {c!r} is not one of the fixture's variables")
        return rho[c[1:]]
    op, *args = c
    if op == "not":
        return not cond_value(args[0], rho)
    if op == "and":
        return all(cond_value(a, rho) for a in args)
    if op == "or":
        return any(cond_value(a, rho) for a in args)
    raise Failure(f"condition {c!r} is not boolean")


def resolve(nodes, rho):
    """Replace each `(@if c (@then …) (@else …))` by the selected branch's contents,
    spliced into the enclosing list."""
    out = []
    for n in nodes:
        if isinstance(n, list) and n and n[0] == "@if":
            branches = {b[0]: b[1:] for b in n[2:]}
            taken = branches.get("@then" if cond_value(n[1], rho) else "@else", [])
            out.extend(resolve(taken, rho))
        elif isinstance(n, list):
            out.append(resolve(n, rho))
        else:
            out.append(n)
    return out


def expand_aliases(nodes):
    """Wax's type aliases, as `--desugar` removes them: drop each top-level definition
    `(@type $n T)` and replace each use `(@type $n)` by `T`."""
    defs = {n[1]: n[2] for n in nodes if isinstance(n, list) and len(n) == 3 and n[0] == "@type"}

    def sub(n):
        if isinstance(n, list) and len(n) == 2 and n[0] == "@type":
            return sub(defs[n[1]])
        return [sub(x) for x in n] if isinstance(n, list) else n
    return [sub(n) for n in nodes
            if not (isinstance(n, list) and len(n) == 3 and n[0] == "@type")]


def stitched(text, rho):
    """A guarded Wax WAT module resolved under `rho`, as plain WAT."""
    return show(expand_aliases(resolve(parse(strip_comments(text)), rho)))


def show(nodes):
    return " ".join(f"({show(n)})" if isinstance(n, list) else n for n in nodes)


class Failure(Exception):
    """A check the script cannot pass: reported, never classified as a verdict."""


def normalize(wasm_tools, text, d, what):
    """`wasm-tools print` of `wasm-tools parse` of `text`, after `wasm-tools validate`
    (all features). Any failure raises `Failure`, so a normalization error is never a
    difference, a commutation result or a verdict. Empty text is `(module)`."""
    src, wasm = d + "/n.wat", d + "/n.wasm"
    for f in (src, wasm):
        if os.path.exists(f):
            os.remove(f)
    with open(src, "w") as f:
        f.write(text if text.strip() else "(module)")
    r = run(wasm_tools, "parse", src, "-o", wasm)
    if r.returncode != 0 or not os.path.isfile(wasm):
        raise Failure(f"{what}: wasm-tools parse failed (exit {r.returncode}): {first_line(r)}")
    # Like harness.py, parallelize across fixtures, not functions in a tiny module.
    r = run(wasm_tools, "validate", "--features", "all", wasm,
            env={"RAYON_NUM_THREADS": "1", **os.environ})
    if r.returncode != 0:
        raise Failure(f"{what}: wasm-tools validate failed: {first_line(r)}")
    r = run(wasm_tools, "print", wasm)
    if r.returncode != 0:
        raise Failure(f"{what}: wasm-tools print failed (exit {r.returncode})")
    if not r.stdout.strip():
        # Every module prints at least `(module)`: an empty print is a tool failure.
        raise Failure(f"{what}: wasm-tools print succeeded with empty output")
    return r.stdout


# The documented exit codes (`tools/wax-full/WaxFullLean.lean`): 0 on success, 1 on a
# diagnostic, one line on standard error; the reference exits 128 on a diagnostic.
CANDIDATE_DIAGNOSTIC = 1
REFERENCE_DIAGNOSTIC = 128


class Outcome:
    """One compiler invocation: `kind` is `accept` (with `text`, freshly written),
    `reject`, or for the candidate `unsupported` (with its exact `line`)."""

    def __init__(self, kind, text=None, line=None, detail="", stderr=""):
        self.kind, self.text, self.line, self.detail = kind, text, line, detail
        self.stderr = stderr


def invoke(tool, exe, path, args, d, name, candidate):
    """Run `exe` with a fresh output path; raise `Failure` on a signal, an undocumented
    exit code, a success without a newly written output, or a candidate diagnostic that
    is not exactly one `unsupported (…)` / `error: …` line on standard error."""
    out = f"{d}/{name}.wat"
    if os.path.exists(out):
        os.remove(out)
    r = run(exe, path, *args, "-o", out)
    what = f"{tool} {' '.join(args)} on {os.path.basename(path)}"
    if r.returncode < 0:
        raise Failure(f"{what}: killed by signal {-r.returncode}")
    if r.returncode == 0:
        if not os.path.isfile(out):
            raise Failure(f"{what}: exit 0 without writing {name}.wat")
        with open(out) as f:
            text = f.read()
        return Outcome("accept", text=text, stderr=r.stderr)
    if candidate:
        lines = r.stderr.splitlines()
        if r.returncode != CANDIDATE_DIAGNOSTIC or r.stdout or len(lines) != 1:
            raise Failure(f"{what}: undocumented failure (exit {r.returncode}, "
                          f"{len(r.stdout)} bytes on stdout, {len(lines)} stderr lines)")
        if lines[0].startswith("unsupported ("):
            return Outcome("unsupported", line=lines[0])
        if lines[0].startswith("error: "):
            return Outcome("reject", line=lines[0])
        raise Failure(f"{what}: unclassified diagnostic {lines[0]!r}")
    if r.returncode != REFERENCE_DIAGNOSTIC:
        raise Failure(f"{what}: undocumented exit code {r.returncode}")
    return Outcome("reject", detail=first_line(r), stderr=r.stderr)


def first_line(r):
    lines = (r.stdout + r.stderr).strip().splitlines()
    return lines[0] if lines else ""


# Resource limits. (name, source, reference warning or None, candidate's exact line or None
# where it must accept, assignments compared where both accept). The reference accepts
# all three: 13 independent guards past its 4096 runs with a truncation warning, a
# 19-input conjunction (two runs) silently. The candidate's region-combination budget
# (262144) and outcome cap (4096) are explicit resource exits, not upstream's run count:
# the 13-input conjunction (8192 combinations, two outcomes) is explored and accepted.
TRUNCATED = "Too many conditional configurations (over 4096); coverage was truncated."


def conj(n):
    vs = ", ".join(f"a{i}" for i in range(n))
    return f"#[if(all({vs}))] {{ fn f() -> i32 {{ 1; }} }}\n"


LIMITS = [
    ("independent13", "".join(f"#[if(a{i})] {{ fn f{i}() {{}} }}\n" for i in range(13)), TRUNCATED,
     "unsupported (module): more than 4096 distinct guard outcomes (4097 found before stopping); "
     "not explored (resource exit, module lane)", []),
    ("conjunction19", conj(19), None,
     "unsupported (module): 524288 region combinations exceed the enumeration budget of 262144 "
     "(resource exit, module lane)", []),
    ("conjunction13", conj(13), None, None,
     [{f"a{i}": True for i in range(13)}, {f"a{i}": i != 5 for i in range(13)}]),
]


def limits(wax, wasm_tools, cand, fail):
    for name, src, warning, want, rhos in LIMITS:
        with tempfile.TemporaryDirectory() as d:
            path = f"{d}/{name}.wax"
            with open(path, "w") as f:
                f.write(src)
            try:
                # One classified invocation each: the warning is read from the same run.
                r = invoke("reference", wax, path, ["-f", "wat", "--unfold"], d, "rw", False)
                warned = TRUNCATED in r.stderr
                c = invoke("candidate", cand, path, ["-f", "wat"], d, "cw", True)
                if r.kind != "accept":
                    fail(f"{name}: the reference rejects: {r.detail}")
                elif warned != (warning is not None):
                    fail(f"{name}: reference truncation warning {'present' if warned else 'absent'}, "
                         f"expected {'present' if warning else 'absent'}")
                elif want is not None:
                    if c.kind != "unsupported" or c.line != want:
                        fail(f"{name}: expected exactly {want!r}, got {c.kind}: {c.line!r}")
                    else:
                        print(f"{name}: reference accepts ({'warns' if warned else 'no warning'}); "
                              "candidate resource exit (expected)")
                elif c.kind != "accept":
                    fail(f"{name}: the candidate gives {c.kind}: {c.line!r}")
                else:
                    for rho in rhos:
                        n_r = normalize(wasm_tools, stitched(r.text, rho), d, f"{name} reference stitched")
                        n_c = normalize(wasm_tools, stitched(c.text, rho), d, f"{name} candidate stitched")
                        if n_r != n_c:
                            fail(f"{name}: stitched outputs differ under {rho}")
                    print(f"{name}: both accept; stitched outputs agree under {len(rhos)} assignments")
            except Failure as e:
                fail(f"{name}: {e}")


def check_fixture(fx, vars_, wax, wasm_tools, cand, report, fail, seen_noncommuting, seen_rejects):
    path = DIR + fx
    with tempfile.TemporaryDirectory() as d:
        r = invoke("reference", wax, path, ["-f", "wat", "--unfold"], d, "rw", False)
        c = invoke("candidate", cand, path, ["-f", "wat"], d, "cw", True)
        # Without `-D`, the reference accepts every fixture except the listed gaps, so a
        # fixture cannot silently turn into a pair of rejections.
        if fx in EXPECT_GAP:
            if r.kind != "reject":
                fail(f"{fx}: listed as a gap, but the reference accepts")
            elif c.kind != "unsupported" or c.line != EXPECT_GAP[fx]:
                fail(f"{fx}: expected exactly {EXPECT_GAP[fx]!r}, got {c.kind}: {c.line!r}")
            else:
                report(f"{fx}: reference rejects; candidate unsupported (known gap)")
        elif r.kind != "accept":
            fail(f"{fx}: the reference rejects ({r.detail}); only EXPECT_GAP fixtures may")
            return
        elif fx in EXPECT_UNSUPPORTED:
            if c.kind == "accept":
                fail(f"{fx}: listed unsupported, but the candidate accepts; remove it from "
                     "EXPECT_UNSUPPORTED so that its stitched output is compared")
            elif c.kind != "unsupported" or c.line != EXPECT_UNSUPPORTED[fx]:
                fail(f"{fx}: expected exactly {EXPECT_UNSUPPORTED[fx]!r}, got {c.kind}: {c.line!r}")
            else:
                report(f"{fx}: reference accepts; candidate unsupported (expected)")
        elif c.kind != "accept":
            fail(f"{fx}: the reference accepts, the candidate gives {c.kind}: {c.line!r}")
            return
        else:
            report(f"{fx}: both accept without -D")
        r_w = r.text if r.kind == "accept" else None
        c_w = c.text if c.kind == "accept" else None
        if r_w is not None and c_w is not None:
            # The unresolved output itself, in order: a dead branch is in no resolved
            # configuration, so only this comparison sees it.
            same = tokens(r_w) == tokens(c_w)
            if fx in UNRESOLVED_TOKEN_EXCEPTIONS:
                if same:
                    fail(f"{fx}: listed in UNRESOLVED_TOKEN_EXCEPTIONS, but the tokens agree (stale)")
            elif not same:
                fail(f"{fx}: the unresolved Wax WAT differs from the reference's in its token sequence")
            else:
                report(f"{fx}: unresolved Wax WAT has the reference's tokens, in order")
        for bits in itertools.product([False, True], repeat=len(vars_)):
            rho = dict(zip(vars_, bits))
            key = ",".join(f"{v}={int(b)}" for v, b in rho.items())
            defs = [x for v, b in rho.items() for x in ("-D", f"{v}={'true' if b else 'false'}")]
            rd = invoke("reference", wax, path, [*defs, "-f", "wat", "--desugar"], d, "rd", False)
            cd = invoke("candidate", cand, path, [*defs, "-f", "wat", "--desugar"], d, "cd", True)
            if rd.kind == "reject" and cd.kind == "reject":
                seen_rejects.add((fx, key))
                if (fx, key) in EXPECT_BOTH_REJECT:
                    report(f"{fx} [{key}]: both reject (pinned)")
                else:
                    fail(f"{fx} [{key}]: both reject; pin it in EXPECT_BOTH_REJECT if intended")
                continue
            if rd.kind != "accept" or cd.kind != "accept":
                fail(f"{fx} [{key}]: -D outcomes differ: reference {rd.kind} ({rd.detail}), "
                     f"candidate {cd.kind} ({cd.line})")
                continue
            n_rd = normalize(wasm_tools, rd.text, d, f"{fx} [{key}] reference -D")
            n_cd = normalize(wasm_tools, cd.text, d, f"{fx} [{key}] candidate -D")
            if n_rd != n_cd:
                fail(f"{fx} [{key}]: candidate -D output differs from the reference's")
            if r_w is None:
                report(f"{fx} [{key}]: -D outputs agree")
                continue
            n_rs = normalize(wasm_tools, stitched(r_w, rho), d, f"{fx} [{key}] reference stitched")
            commutes = n_rs == n_rd
            if (fx, key) in REFERENCE_NONCOMMUTING:
                seen_noncommuting.add((fx, key))
                reason, in_stitched, in_specialized = REFERENCE_NONCOMMUTING[(fx, key)]
                if commutes:
                    fail(f"{fx} [{key}]: listed as not commuting, but it does (stale entry)")
                elif in_stitched not in n_rs or in_specialized not in n_rd:
                    fail(f"{fx} [{key}]: the reference does not commute, but not as listed: "
                         f"expected {in_stitched!r} stitched and {in_specialized!r} under -D")
                else:
                    report(f"{fx} [{key}]: reference does not commute (known: {reason}; "
                           f"{in_stitched} vs {in_specialized})")
            elif commutes:
                report(f"{fx} [{key}]: reference commutes")
            else:
                fail(f"{fx} [{key}]: the reference's stitched output resolved under {key} "
                     "differs from its -D compile; list it in REFERENCE_NONCOMMUTING with a reason")
            if c_w is not None:
                n_cs = normalize(wasm_tools, stitched(c_w, rho), d, f"{fx} [{key}] candidate stitched")
                if n_cs != n_rs:
                    fail(f"{fx} [{key}]: candidate's stitched output resolved under {key} "
                         "differs from the reference's (valid but different selection?)")
                else:
                    report(f"{fx} [{key}]: stitched outputs agree; -D outputs agree")
            else:
                report(f"{fx} [{key}]: -D outputs agree")


def main():
    wax, wasm_tools, cand = sys.argv[1:4]
    ok = True

    def fail(msg):
        nonlocal ok
        ok = False
        print("FAIL " + msg)

    def run_fixture(fx):
        # Each fixture owns its scratch directory. Keep diagnostics and coverage
        # local too, including anything recorded before a tool failure.
        messages = []
        noncommuting, rejects = set(), set()

        def report(msg):
            messages.append((print, msg))

        def reject(msg):
            messages.append((fail, msg))

        try:
            check_fixture(fx, FIXTURES[fx], wax, wasm_tools, cand, report, reject, noncommuting, rejects)
        except Failure as e:
            reject(f"{fx}: {e}")
        return messages, noncommuting, rejects

    seen_noncommuting, seen_rejects = set(), set()
    with ThreadPoolExecutor(max_workers=4) as pool:
        for messages, noncommuting, rejects in pool.map(run_fixture, FIXTURES):
            for emit, msg in messages:
                emit(msg)
            seen_noncommuting.update(noncommuting)
            seen_rejects.update(rejects)
    check_rejected(wax, cand, fail)
    check_form_rejected(wax, wasm_tools, cand, fail)
    limits(wax, wasm_tools, cand, fail)
    for k in set(REFERENCE_NONCOMMUTING) - seen_noncommuting:
        fail(f"{k}: REFERENCE_NONCOMMUTING entry not exercised")
    for k in set(EXPECT_BOTH_REJECT) - seen_rejects:
        fail(f"{k}: EXPECT_BOTH_REJECT entry not exercised")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
