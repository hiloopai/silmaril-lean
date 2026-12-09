"""Check Rust 1.85.0 Edition 2024 extern-block syntax without linking."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


RUSTC = ["rustc", "+1.85.0"]
RUSTC_COMMIT = "4d91de4e48198da2e33413efdcd9cd2cc0c46688"
MODES = ["-Zparse-crate-root-only", "-Zno-analysis", "--emit=metadata"]


def probe(name, source, output, parse_error=None, later_error=None, metadata_error=None,
          target="x86_64-unknown-linux-gnu"):
    print(f"{name}: {source}")
    expected_errors = (parse_error, later_error or parse_error, metadata_error or later_error or parse_error)
    for mode, expected in zip(MODES, expected_errors):
        env = os.environ | {"RUSTC_BOOTSTRAP": "1"} if mode.startswith("-Z") else None
        result = subprocess.run(
            RUSTC
            + ["--edition=2024", "--target", target, "--crate-type=lib", "--crate-name=probe", "-A", "dead_code",
               "--error-format=json", mode, "-o", str(output), "-"],
            input=source, text=True, capture_output=True, env=env,
        )
        diagnostics = []
        warnings = []
        for line in result.stderr.splitlines():
            if line.startswith("{"):
                diag = json.loads(line)
                if diag["level"] == "error" and not diag["message"].startswith("aborting due"):
                    code = (diag["code"] or {}).get("code")
                    diagnostics.append(f"{code}: {diag['message']}" if code else diag["message"])
                if diag["level"] == "warning" and not diag["message"].endswith("warning emitted"):
                    warnings.append(diag["message"])
        if expected is None:
            passed = result.returncode == 0
        else:
            passed = result.returncode != 0 and any(expected in diag for diag in diagnostics)
        if not passed:
            raise RuntimeError(f"{name} ({mode}) expected {expected!r}\n{result.stderr}")
        print(f"  {mode}: {'accepted' if result.returncode == 0 else '; '.join(diagnostics)}")
        for warning in warnings:
            print(f"    warning: {warning}")


def probe_parameters(output):
    for scope, template in [
        ("file", "unsafe extern { MEMBER }"),
        ("inline module", "mod m { unsafe extern { #[allow(dead_code)] pub(in crate::m) unsafe MEMBER } }"),
        ("function body", "fn outer() { unsafe extern { MEMBER } }"),
    ]:
        probe(f"wildcard in {scope}", template.replace("MEMBER", "fn f(_: u8);"), output)
        probe(f"mutable binding in {scope}", template.replace("MEMBER", "fn f(mut x: u8);"),
              output, later_error="E0130")
    probe("mixed parameters and trailing comma",
          'unsafe extern "C" { pub safe fn f(_: u8, r#mut: u16, _: *const u8,) -> (); fn g(); }',
          output)
    probe("duplicate names with wildcard", "unsafe extern { fn f(x: u8, _: u8, r#x: u16); }",
          output)
    probe("raw and Unicode mutable bindings", "unsafe extern { safe fn f(mut r#safe: u8, mut é: u8); }",
          output, later_error="E0130")
    probe("lifetime-generic wildcard", "unsafe extern { fn f<'a>(_: &'a u8); }", output)
    probe("attributed wildcard", "unsafe extern { fn f(#[allow(unused)] _: u8); }", output)
    probe("type-generic wildcard", "unsafe extern { fn f<T>(_: T); }", output, metadata_error="E0044")
    for name, member, error in [
        ("destructuring pattern", "fn f((x, _): (u8, u8));", "E0130"),
        ("ref binding", "fn f(ref x: u8);", "E0130"),
        ("receiver", "fn f(&self);", "`self` parameter is only allowed in associated functions"),
        ("foreign function body", "fn f(_: u8) {}", "incorrect function inside `extern` block"),
    ]:
        probe(name, f"unsafe extern {{ {member} }}", output, later_error=error)
    for name, member, error in [
        ("mutable wildcard", "fn f(mut _: u8);", "must be followed by a named binding"),
        ("raw wildcard", "fn f(r#_: u8);", "cannot be a raw identifier"),
        ("untyped wildcard", "fn f(_);", "found `)`"),
    ]:
        probe(name, f"unsafe extern {{ {member} }}", output, parse_error=error)


def probe_foreign_parameter_attrs(output):
    attr = "#[allow(unused)]"
    for name, source in [
        ("attributed raw name and fixed wildcard",
         f'unsafe extern "C" {{ fn f({attr} r#type: u8, {attr} _: i32,); }} struct Tail;'),
        ("decoration on multiple fixed parameters",
         f"unsafe extern {{ fn f({attr} #[allow(dead_code)] x: u8, {attr} y: u8); fn g(); }}"),
        ("attributed unnamed marker and trailing comma",
         f"unsafe extern {{ fn f({attr} ...,); }}"),
        ("attributed fixed parameter and named marker",
         f'unsafe extern "C-unwind" {{ fn f({attr} _: i32, {attr} args: ...); }}'),
        ("multiple attributes on zero-fixed wildcard marker",
         f'unsafe extern r#"C"# {{ fn f({attr} #[allow(dead_code)] _: ...,); }}'),
        ("inline module with restricted safe member and raw marker binder",
         f"mod m {{ unsafe extern {{ #[allow(dead_code)] pub(in crate::m) safe fn f({attr} r#mut: ...); }}"
         " struct Tail; } struct End;"),
        ("function-local block with attributed mixed parameters",
         f"fn f() {{ unsafe extern {{ fn g({attr} _: u8, {attr} args: ...); }} () }}"),
        ("cfg disables a fixed parameter with an unresolved type",
         "unsafe extern { fn f(#[cfg(any())] x: Missing, #[cfg_attr(all(), allow(unused))] _: u8); }"),
        ("cfg disables a marker before ABI validation",
         'unsafe extern "Rust" { fn f(#[cfg(any())] ...); }'),
    ]:
        probe(name, source, output)
    for name, params, error in [
        ("attribute between name and colon", f"x {attr}: u8", "found `#`"),
        ("attributed fixed type", f"x: {attr} u8", "attributes cannot be applied to a function parameter's type"),
        ("attribute after variadic binder colon", f"x: {attr} ...",
         "attributes cannot be applied to a function parameter's type"),
        ("dangling parameter attribute", f"x: u8, {attr}", "expected parameter name"),
        ("inner parameter attribute", "#![allow(unused)] _: u8", "an inner attribute is not permitted"),
        ("empty parameter attribute path", "#[] _: u8", "expected identifier"),
        ("attributed split dots", f"{attr} . . .", "expected parameter name"),
    ]:
        probe(name, f"unsafe extern {{ fn f({params}); }}", output, parse_error=error)
    for name, params, error in [
        ("unresolved parameter attribute", "#[unknown_foreign_attr] _: u8", "cannot find attribute"),
        ("parameter doc comment", "/// é\n x: u8", "documentation comments cannot be applied to function parameters"),
        ("disallowed built-in parameter attribute", "#[unsafe(no_mangle)] _: u8",
         "the only allowed built-in attributes in function parameters"),
        ("attributed mutable name", f"{attr} mut x: u8", "E0130"),
        ("attributed mutable marker binder", f"{attr} mut args: ...", "E0130"),
        ("attributed nonterminal marker", f"{attr} ..., x: u8", "must be the last argument"),
        ("repeated attributed markers", f"{attr} ..., {attr} _: ...", "must be the last argument"),
    ]:
        probe(name, f"unsafe extern {{ fn f({params}); }}", output, later_error=error)
    probe("attributed non-C variadic marker", f'unsafe extern "Rust" {{ fn f({attr} ...); }}',
          output, metadata_error="E0045")


def probe_extern_remainders(output):
    probe("unstable foreign type", "unsafe extern { type Opaque; }", output, metadata_error="E0658")
    probe("extern crate aliases and inline module", "extern crate core as other; mod m { extern crate core; }",
          output)
    probe("file extern function with body", 'pub unsafe extern "C" fn f() {}', output)
    probe("file type alias and tuple struct", "type Alias = u8; pub struct S(pub Alias);", output)


def probe_unranked_predicates(output):
    member = ("fn f<'a>(#[allow(unused)] _: &'a u8) -> u8 "
              "where u8: r#Copy, 'a: 'static, for<'λ> &'λ u8: Copy,;")
    block = "unsafe extern { " + member + " fn next(); }"
    for placement, source in [
        ("file", block + " struct Tail;"),
        ("inline module", "mod m { " + block + " struct Tail; }"),
        ("local statement", "fn outer() { " + block + " let _tail = (); }"),
    ]:
        probe("mixed unranked, lifetime and ranked predicates in " + placement, source, output)
    probe("shared tuple subject and resolved custom bare trait",
          "trait Rel {} impl Rel for (u8, u16) {} unsafe extern { fn f() where (u8, u16): Rel; }",
          output)
    probe("qualified and multiple trait bounds remain outside the Lean profile",
          "unsafe extern { fn f() where u8: core::marker::Copy + Send; }", output)
    for name, member, error in [
        ("missing colon", "fn f() where u8 Copy;", "found `Copy`"),
        ("before parameters", "fn f where u8: Copy ();", "missing parameters for function definition"),
        ("before return", "fn f() where u8: Copy -> u8;", "return type should be specified after"),
        ("missing terminator", "fn f() where u8: Copy", "found `}`"),
    ]:
        probe("unranked predicate " + name, f"unsafe extern {{ {member} }}", output, parse_error=error)
    probe("unresolved unranked subject", "unsafe extern { fn f() where Missing: Copy; }",
          output, later_error="E0412")
    probe("unresolved unranked trait", "unsafe extern { fn f() where u8: Absent; }",
          output, later_error="E0405")
    probe("foreign body with unranked predicate", "unsafe extern { fn f() where u8: Copy {} }",
          output, later_error="incorrect function inside `extern` block")
    for binder in ["T", "const N: usize"]:
        probe("unranked predicate does not permit foreign generics: " + binder,
              f"unsafe extern {{ fn f<{binder}>() where u8: Copy; }}", output, metadata_error="E0044")
    probe("unsatisfied concrete trait obligation in declaration alone",
          "unsafe extern { fn f() where String: Copy; }", output, metadata_error="E0277")


def probe_ranked_predicates(output):
    member = "fn f<'a>(#[allow(unused)] _: &'a u8) -> u8 where for<'λ> &'λ u8: Copy, 'a: 'static,;"
    block = "unsafe extern { " + member + " fn next(); }"
    for placement, source in [
        ("file", block + " struct Tail;"),
        ("inline module", "mod m { " + block + " struct Tail; }"),
        ("local statement", "fn outer() { " + block + " let _tail = (); }"),
    ]:
        probe("mixed ranked and lifetime predicates in " + placement, source, output)
    probe("resolved custom bare trait",
          "trait Rel {} impl Rel for &u8 {} unsafe extern { fn f() where for<'a> &'a u8: Rel; }",
          output)
    probe("rustc admits multiple ranked binders and trait bounds outside the Lean profile",
          "unsafe extern { fn f() where for<'a, 'b> (&'a u8, &'b u8): Copy + Send; }", output)
    probe("ranked predicate without colon", "unsafe extern { fn f() where for<'a> &'a u8 Copy; }",
          output, parse_error="found `Copy`")
    probe("unresolved ranked trait", "unsafe extern { fn f() where for<'a> &'a u8: Absent; }",
          output, later_error="E0405")
    probe("foreign body with ranked predicate", "unsafe extern { fn f() where for<'a> &'a u8: Copy {} }",
          output, later_error="incorrect function inside `extern` block")
    for binder in ["T", "const N: usize"]:
        probe("foreign function generic restriction: " + binder,
              f"unsafe extern {{ fn f<{binder}>() where for<'a> &'a u8: Copy; }}",
              output, metadata_error="E0044")
        probe("unstable ranked binder: " + binder,
              f"unsafe extern {{ fn f() where for<{binder}> u8: Copy; }}",
              output, metadata_error="E0658")
    obligation = "unsafe extern { fn f() where for<'a> &'a core::cell::Cell<u8>: Send; }"
    probe("unsatisfied ranked obligation in declaration alone", obligation, output)
    probe("unsatisfied ranked obligation at use (never linked or run)",
          obligation + " pub fn check() { unsafe { f() } }", output, metadata_error="E0277")


def probe_lifetime_headers(output, cross_targets):
    block = (
        "unsafe extern \"C\" { #[allow(unused)] pub safe fn f<#[allow(unused)] 'λ, "
        "'r#type: 'λ + 'static +,>(#[allow(unused)] _: &'r#type u8, "
        "#[allow(unused)] args: ...,) -> &'λ u8 where 'r#type: 'λ +, 'λ: 'static,; fn g(); }"
    )
    for placement, source in [
        ("file", block + " struct Tail;"),
        ("inline module", "mod m { " + block.replace("pub safe", "pub(in crate::m) safe")
         + " struct Tail; } struct End;"),
        ("local inner block", "fn outer() { { " + block + " let x = (); x } }"),
    ]:
        probe("decorated lifetime header in " + placement, source, output)

    for name, member in [
        ("empty angles and where", "fn f<>() where;"),
        ("empty bounds", "fn f<'a:>() where 'a:;"),
        ("static where subject without angles", "fn f() where 'static: 'static;"),
        ("raw static in bounds and predicates", "fn f<'a: 'r#static>() where 'r#static: 'static;"),
        ("outer docs on a lifetime binder", "fn f</// é\n 'a>(_: &'a u8);"),
        ("configuration removes binder", "fn f<#[cfg(any())] 'a>();"),
        ("adjacent type predicate", "fn f<'a>(_: &'a u8) where &'a u8: Copy;"),
        ("higher-ranked type predicate", "fn f() where for<'a> &'a u8: Copy;"),
    ]:
        probe(name, f"unsafe extern {{ {member} }}", output)
    for name, member, error in [
        ("inner attribute on lifetime binder", "fn f<#![allow(unused)] 'a>();", "inner attribute"),
        ("attribute on lifetime bound", "fn f<'a: #[allow(unused)] 'static>();", "found `#`"),
        ("attribute before lifetime predicate", "fn f<'a>() where #[allow(unused)] 'a: 'static;", "found `#`"),
        ("attribute after lifetime binder", "fn f<'a #[allow(unused)]>();", "found `#`"),
        ("dangling lifetime attribute", "fn f<#[allow(unused)]>();", "attribute without generic parameters"),
        ("joint double colon in bounds", "fn f<'a::'static>();", "found `::`"),
        ("missing lifetime comma", "fn f<'a 'b>();", "found `'b`"),
        ("split lifetime token", "fn f<' a>();", "E0762"),
        ("missing closing angle", "fn f<'a();", "found `(`"),
        ("leading lifetime comma", "fn f<,'a>();", "found `,`"),
        ("repeated plus", "fn f<'a: 'static ++>();", "found `+`"),
        ("leading predicate comma", "fn f<'a>() where , 'a: 'static;", "found `,`"),
        ("reserved lifetime keyword", "fn f<'type>();", "lifetimes cannot use keyword names"),
        ("raw placeholder lifetime", "fn f<'r#_>();", "cannot be a raw lifetime"),
    ]:
        probe(name, f"unsafe extern {{ {member} }}", output, parse_error=error)
    for name, member, error in [
        ("static binder", "fn f<'static>();", "E0262"),
        ("raw static binder", "fn f<'r#static>();", "E0262"),
        ("placeholder binder", "fn f<'_>();", "E0637"),
        ("placeholder where subject", "fn f<'a>() where '_: 'a;", "E0637"),
        ("placeholder bound", "fn f<'a>() where 'a: '_;", "E0637"),
        ("placeholder declaration bound", "fn f<'a: '_>();", "E0637"),
        ("unresolved lifetime attribute", "fn f<#[nope] 'a>();", "cannot find attribute"),
        ("duplicate raw and plain lifetime names", "fn f<'r#name, 'name>();", "E0403"),
        ("undeclared lifetime bound", "fn f<'a: 'b>();", "E0261"),
        ("body on lifetime-generic foreign function", "fn f<'a>() {}", "incorrect function inside `extern` block"),
    ]:
        probe(name, f"unsafe extern {{ {member} }}", output, later_error=error)
    for member in ["fn f<T>();", "fn f<const N: usize>();", "fn f<'a, T>(_: &'a T);",
                   "fn f<'a, const N: usize>();"]:
        probe("non-lifetime generic parameter", f"unsafe extern {{ {member} }}", output, metadata_error="E0044")
    probe("non-C variadic under a lifetime header",
          'unsafe extern "Rust" { fn f<\'a>(_: &\'a u8, ...) where \'a: \'static; }',
          output, metadata_error="E0045")
    if cross_targets:
        for target in ["i686-pc-windows-msvc", "wasm32-unknown-unknown"]:
            probe("C lifetime header on " + target, block, output, target=target)


def probe_variadics(output):
    for literal, metadata_error in [
        ("", None),
        ('"C"', None),
        ('r##"C"##', None),
        ('"C-unwind"', None),
        ('r#"C-unwind"#', None),
        (r'"\x43"', None),
        ('"cdecl"', None),
        ('"Rust"', "E0045"),
        ('"system"', "E0658"),
        ('"win64"', "E0658"),
        ('"unknown"', "E0703"),
    ]:
        abi = " " + literal if literal else ""
        for params in ["x: i32, ...", "...", "x: i32, args: ...", "r#mut: ...,"]:
            probe(f"variadic ABI {literal or '(omitted)'} with {params}",
                  f"unsafe extern{abi} {{ fn f({params}); }}", output,
                  metadata_error=metadata_error)

    probe("wildcard and inner module with trailing marker comma",
          'mod m { unsafe extern "C-unwind" { #[allow(dead_code)] '
          'pub(in crate::m) unsafe fn f(x: i32, _: i32, ..., ) -> i32; } }', output)
    probe("inline module with wildcard marker",
          'mod m { unsafe extern "C-unwind" { #[allow(dead_code)] '
          'pub(in crate::m) unsafe fn f(_: i32, _: ...,); } }', output)
    for case, params in [
        ("fixed wildcard and marker", "_: i32, ..."),
        ("zero fixed", "..."),
        ("zero fixed with trailing comma", "...,"),
        ("named marker", "x: i32, args: ..."),
        ("named marker with trailing comma", "x: i32, args: ...,"),
        ("named marker with zero fixed", "args: ..."),
        ("named marker with zero fixed and trailing comma", "args: ...,"),
        ("wildcard-named marker", "x: i32, _: ..."),
        ("wildcard-named marker with zero fixed", "_: ...,"),
        ("raw keyword marker", "r#type: ..."),
        ("raw mut marker", "x: i32, r#mut: ...,"),
        ("contextual safe marker", "safe: ..."),
        ("Unicode marker", "é: ...,"),
        ("marker repeating a fixed parameter name", "x: i32, r#x: ..."),
        ("attributed marker", "#[allow(unused)] args: ..."),
        ("trailing marker comma", "x: i32, ...,"),
    ]:
        probe(case, f'unsafe extern "C" {{ safe fn f({params}); }}', output)
    for case, params in [
        ("nonterminal marker", "x: i32, ..., y: i32"),
        ("repeated marker", "x: i32, ..., ..."),
        ("nonterminal named marker", "args: ..., x: i32"),
        ("repeated named markers", "args: ..., more: ..."),
        ("repeated unnamed and named markers", "x: i32, ..., more: ..."),
    ]:
        probe(case, f'unsafe extern "C" {{ fn f({params}); }}', output,
              later_error="must be the last argument")
    for case, params in [
        ("mutable named marker", "mut args: ..."),
        ("mutable raw named marker", "x: i32, mut r#type: ...,"),
        ("ref marker", "ref args: ..."),
        ("destructured marker", "(args, _): ..."),
    ]:
        probe(case, f'unsafe extern "C" {{ fn f({params}); }}', output, later_error="E0130")
    for case, params, error in [
        ("split dots", "x: i32, . . .", "expected parameter name"),
        ("split after two dots", "x: i32, .. .", "unexpected token"),
        ("split before two dots", "x: i32, . ..", "expected parameter name"),
        ("comment between dots", "x: i32, ./**/..", "expected parameter name"),
        ("four dots", "x: i32, ....", "unexpected token"),
        ("missing fixed separator", "x: i32 ...", "found `...`"),
        ("missing separator before named marker", "x: i32 args: ...", "found `args`"),
        ("split named dots", "args: .. .", "expected type"),
        ("comment inside named dots", "args: ./**/..", "expected type"),
        ("four named dots", "args: ....", "found `.`"),
        ("joint colon pair", "args::...", "expected identifier"),
        ("raw wildcard marker", "r#_: ...", "cannot be a raw identifier"),
        ("unraw mut as identifier", "mut: ...", "expected identifier"),
        ("mutable wildcard marker", "mut _: ...", "must be followed by a named binding"),
        ("reserved binder", "gen: ...", "found reserved keyword `gen`"),
        ("receiver marker", "self: ...", "E0743"),
    ]:
        probe(case, f'unsafe extern "C" {{ fn f({params}); }}', output, parse_error=error)


def probe_abi_literals(output, cross_targets):
    literals = [
        ('"C"', None, None, None),
        ('r##"C"##', None, None, None),
        (r'"\x43"', None, None, None),
        (r'"\u{43}"', None, None, None),
        (r'"\u{0_043}"', None, None, None),
        ('"\\\n  C"', None, None, None),
        ('"\\u{0_043_}\\\n \t\\x2dunwind"', None, None, None),
        ('"c\\\r\n \tdecl\\u{00002D}unwind"', None, None, None),
        (r'"\u{052}ust"', None, None, "E0045"),
        (r'"\u{0_E9}"', None, "E0703", "E0703"),
        ('"C-unwind"', None, None, None),
        ('r#"C-unwind"#', None, None, None),
        (r'"\x43\u{2D}unw\x69nd"', None, None, None),
        ('"cdecl"', None, None, None),
        ('r#"cdecl"#', None, None, None),
        (r'"\x63de\u{63}l"', None, None, None),
        ('"cdecl-unwind"', None, None, None),
        ('r"cdecl-unwind"', None, None, None),
        (r'"cdecl\x2dunwind"', None, None, None),
        ('"system"', None, None, "E0658"),
        ('"sysv64"', None, None, "E0658"),
        ('"stdcall"', None, "E0570", "E0570"),
        ('"Fictional"', None, "E0703", "E0703"),
        ('"é"', None, "E0703", "E0703"),
        (r'r#"\x43"#', None, "E0703", "E0703"),
        ('"C"suffix', "suffixes on string literals are invalid", None, None),
        ('r#"C"#suffix', "suffixes on string literals are invalid", None, None),
        (r'"\x4G"', "invalid character in numeric character escape", None, None),
        (r'"\x4"', "numeric character escape is too short", None, None),
        (r'"\xC3"', "out of range hex escape", None, None),
        (r'"\u{D800}"', "invalid unicode character escape", None, None),
        (r'"\u{110000}"', "invalid unicode character escape", None, None),
        (r'"\u{}"', "empty unicode escape", None, None),
        (r'"\u{_43}"', "invalid start of unicode escape", None, None),
        (r'"\u{0000043}"', "overlong unicode escape", None, None),
        (r'"\q"', "unknown character escape", None, None),
        ('b"C"', "non-string ABI literal", None, None),
    ]
    for literal, parse_error, fixed_error, variadic_error in literals:
        for params, expected in [("x: i32", fixed_error), ("x: i32, args: ...", variadic_error)]:
            probe(f"ABI spelling {literal!r}", f"unsafe extern {literal} {{ fn f({params}); }}", output,
                  parse_error=parse_error, metadata_error=expected)

    if cross_targets:
        for target in ["i686-pc-windows-msvc", "wasm32-unknown-unknown"]:
            for literal in ['"C"', '"C-unwind"', '"cdecl"', '"cdecl-unwind"', r'"\x63decl"', '"stdcall"']:
                for params in ["x: i32", "x: i32, ..."]:
                    expected = None
                    if literal == '"stdcall"':
                        if target == "wasm32-unknown-unknown":
                            expected = "E0570"
                        elif "..." in params:
                            expected = "E0045"
                    probe(f"{target} ABI {literal}", f"unsafe extern {literal} {{ fn f({params}); }}",
                          output, metadata_error=expected, target=target)


def probe_inner_attributes(output):
    for name, source in [
        ("inner attribute with no members", "unsafe extern { #![allow(dead_code)] }"),
        ("trivia within inner attribute prefix", "unsafe extern { # /* x */ ! [allow(dead_code)] }"),
        ("line doc, cfg and file sibling", "unsafe extern { //! é\n #![cfg(any())] fn f(); } struct Tail;"),
        ("leading inner attrs before a decorated foreign function",
         "unsafe extern { //! é\n #![allow(dead_code)] #[allow(dead_code)] pub(crate) safe fn f(_: u8); }"),
        ("inline module, block doc, decorated mutable static and siblings",
         'mod m { #![allow(dead_code)] unsafe extern "C" { /*! β */ #![allow(dead_code)] /// item\n'
         ' pub(in crate::m) unsafe static mut X: u8; } struct Tail; } struct End;'),
        ("inner unsafe attribute wrapper", "unsafe extern { #![unsafe(no_mangle)] fn f(); }"),
        ("function-local extern block", "fn outer() { unsafe extern { #![allow(dead_code)] fn f(); } }"),
    ]:
        probe(name, source, output)
    for name, contents, error in [
        ("inner after outer attribute", "#[allow(dead_code)] #![allow(dead_code)] fn f();",
         "an inner attribute is not permitted following an outer attribute"),
        ("inner doc after outer doc", "/// member\n //! block docs\n fn f();", "E0753"),
        ("inner after member", "fn f(); #![allow(dead_code)] fn g();",
         "an inner attribute is not permitted in this context"),
        ("inner doc after member", "static X: u8; /*! doc */", "E0584"),
        ("inner after visibility", "#![allow(dead_code)] pub(crate) #![allow(dead_code)] fn f();",
         "visibility `pub(crate)` is not followed by an item"),
        ("dangling outer attribute", "#![allow(dead_code)] #[allow(dead_code)]",
         "expected item after attributes"),
        ("empty inner brackets", "#![] fn f();", "expected identifier"),
        ("wrong inner delimiter", "#!(allow(dead_code)) fn f();", "expected `[`, found `(`"),
        ("missing inner brackets", "#!", "expected `[`, found `}`"),
    ]:
        probe(name, f"unsafe extern {{ {contents} }} struct Tail;", output, parse_error=error)
    probe("unresolved inner attribute", "unsafe extern { #![fictional] fn f(); }",
          output, later_error="cannot find attribute")
    probe("enclosing visibility with legal inner attribute",
          "pub unsafe extern { #![allow(dead_code)] fn f(); }", output, later_error="E0449")
    probe("inner attribute before foreign type", "unsafe extern { #![allow(dead_code)] type F; }",
          output, metadata_error="E0658")
    probe("inner attribute before expandable foreign macro",
          "macro_rules! mk { () => { fn f(); } } unsafe extern { #![allow(dead_code)] mk!(); }", output)
    probe("inner attribute before unresolved foreign macro",
          "unsafe extern { #![allow(dead_code)] missed!(); }", output, later_error="cannot find macro")


def probe_foreign_macros(output):
    emit = "macro_rules! emit { ($($tokens:tt)*) => { $($tokens)* } } "
    empty = "macro_rules! empty { () => {} } "
    for name, source in [
        ("parentheses emitting a function", emit + "unsafe extern { emit!(fn f();); static X: u8; } struct Tail;"),
        ("brackets emitting a static", emit + "unsafe extern { emit![static X: u8;]; fn f(); }"),
        ("braces followed by another member", emit + "unsafe extern { emit!{fn f();} fn tail(); }"),
        ("empty expansion in each delimiter form", empty + "unsafe extern { empty!(); empty![]; empty!{} }"),
        ("rooted raw macro path", "extern crate self as probe_alias; "
         "#[macro_export] macro_rules! r#type { () => {} } "
         "unsafe extern { ::probe_alias::r#type!(); }"),
        ("inline module with attrs, contextual macro name and siblings",
         "macro_rules! safe { () => {} } mod m { unsafe extern { #![allow(dead_code)] "
         "/// doc\n #[allow(dead_code)] safe!{} pub(crate) safe fn f(); } struct Tail; } struct End;"),
        ("cfg-disabled unresolved macro", "unsafe extern { #[cfg(any())] missing!(); }"),
    ]:
        probe(name, source, output)
    for name, body, error in [
        ("brace with semicolon", "empty!{}; fn tail();", "non-item in item list"),
        ("paren without semicolon", "empty!() fn tail();", "braces or followed by a semicolon"),
        ("bracket without semicolon", "empty![]", "braces or followed by a semicolon"),
        ("doubled semicolon", "empty!();;", "non-item in item list"),
        ("missing group", "empty!;", "expected one of `(`, `[`, or `{`"),
        ("joint inequality in place of bang", "empty!=();", "found `!=`"),
        ("public invocation", "pub empty!();", "can't qualify macro invocation with `pub`"),
        ("restricted visibility after attr", "#[allow(dead_code)] pub(crate) empty!{}", "can't qualify macro invocation with `pub`"),
        ("unsafe prefix on invocation", "unsafe empty!();", "non-item in item list"),
        ("safe prefix on invocation", "safe empty!();", "expected one of `!` or `::`"),
        ("named macro definition", "macro_rules! inner { () => {} }", "macro definition is not supported"),
        ("late inner attr after invocation", "empty!(); #![allow(dead_code)] fn f();",
         "an inner attribute is not permitted in this context"),
    ]:
        probe(name, empty + f"unsafe extern {{ {body} }} struct Tail;", output, parse_error=error)
    probe("unresolved invocation", "unsafe extern { missing!(); }",
          output, later_error="cannot find macro")
    probe("invalid expansion to a struct", emit + "unsafe extern { emit!(struct S;); }",
          output, later_error="struct is not supported in `extern` blocks")
    probe("expansion to an unstable foreign type", emit + "unsafe extern { emit!(type F;); }",
          output, metadata_error="E0658")


def probe_local_extern(output):
    for name, source in [
        ("local extern before let, expression, tail and following function",
         'fn first() { unsafe extern "C" { safe fn f(); } let x = (); (); x } fn next() {}'),
        ("local extern in an inner block",
         "fn outer() { { unsafe extern { static X: u8; } let x = (); x }; () }"),
        ("local extern in a block initializer", "fn outer() { let x = { unsafe extern {} () }; x }"),
        ("local extern after let and expression", "fn outer() { let x = (); (); unsafe extern {} x }"),
        ("local extern between local item siblings",
         "fn outer() { fn before() {} unsafe extern {} fn after() {} let x = (); x }"),
        ("terminal local item", "fn outer() { unsafe extern {} }"),
        ("empty statement after local extern", "fn outer() { unsafe extern {}; () }"),
        ("local outer and inner attributes",
         'fn outer() { /// doc\n #[allow(dead_code)] unsafe extern r#"C"# '
         "{ #![allow(dead_code)] fn f(); } () }"),
        ("local cfg suppresses unresolved invocation",
         "fn outer() { #[cfg(any())] unsafe extern { unresolved!(); } () }"),
        ("local declaration visibility and safety",
         "fn outer() { unsafe extern { pub safe fn f(); pub(crate) unsafe static mut X: u8; } }"),
        ("local member restricted visibility in module",
         "mod m { fn outer() { unsafe extern { pub(in crate::m) safe fn f(); } } }"),
        ("local macro expands to foreign declaration",
         "macro_rules! make { () => { fn f(); } } fn outer() { unsafe extern { make!(); } }"),
        ("local extern function definition", 'fn outer() { unsafe extern "C" fn f() {} }'),
        ("local extern crate statement", "fn outer() { extern crate core; }"),
        ("raw name at statement position", "fn outer() { let r#unsafe = (); r#unsafe }"),
    ]:
        probe(name, source, output)
    for name, source, error in [
        ("safe block qualifier", "fn outer() { safe extern {} }", "found keyword `extern`"),
        ("wrong delimiter", "fn outer() { unsafe extern () }", "expected `fn`, found `(`"),
        ("unclosed local block", "fn outer() { unsafe extern {", "unclosed delimiter"),
        ("missing child semicolon", "fn outer() { unsafe extern { fn f() } let x = (); x }", "found `}`"),
        ("extern item in initializer expression", "fn outer() { let x = unsafe extern {}; }",
         "expected `{`, found keyword `extern`"),
        ("extern item in argument expression", "fn outer() { sink(unsafe extern {}); }",
         "expected `{`, found keyword `extern`"),
        ("extern item in parenthesized expression", "fn outer() { (unsafe extern {}) }",
         "expected `{`, found keyword `extern`"),
    ]:
        probe(name, source, output, parse_error=error)
    for name, source, error in [
        ("local enclosing visibility", "fn outer() { pub unsafe extern {} }", "E0449"),
        ("local enclosing restricted visibility", "fn outer() { pub(crate) unsafe extern {} }", "E0449"),
        ("local block without unsafe", 'fn outer() { extern "C" {} }', "extern blocks must be unsafe"),
        ("body on local foreign fn", "fn outer() { unsafe extern { fn f() {} } }",
         "incorrect function inside `extern` block"),
        ("unresolved type in local foreign fn", "fn outer() { unsafe extern { fn f(_: Missing); } }", "E0412"),
        ("unresolved local foreign macro", "fn outer() { unsafe extern { make!(); } }", "cannot find macro"),
    ]:
        probe(name, source, output, later_error=error)
    probe("unknown local ABI", 'fn outer() { unsafe extern "Fictional" { fn f(); } }',
          output, metadata_error="E0703")
    probe("experimental local foreign type", "fn outer() { unsafe extern { type F; } }",
          output, metadata_error="E0658")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cross-targets", action="store_true",
                        help="also probe i686-pc-windows-msvc and wasm32-unknown-unknown")
    args = parser.parse_args()
    version = subprocess.check_output(RUSTC + ["-vV"], text=True)
    if f"commit-hash: {RUSTC_COMMIT}" not in version.splitlines():
        raise RuntimeError(f"unexpected rustc version:\n{version}")
    print(version, end="\n")
    with TemporaryDirectory() as work:
        output = Path(work) / "probe.rmeta"
        for family, declarations in [
            ("function", ["fn f(x: u8) -> u8", "safe fn safe()", "unsafe fn r#safe()"]),
            ("static", ["safe static A: u8", "static B: u8", "unsafe static C: u8"]),
            ("static mut", ["unsafe static mut A: u8", "static mut B: u8", "safe static mut C: u8"]),
        ]:
            public, crate, ancestor = declarations
            probe(family, f"unsafe extern {{ pub {public}; pub(crate) {crate}; }} "
                  "mod m { unsafe extern { #[allow(dead_code)] "
                  f"pub(in crate::m) {ancestor}; }} }}", output)
            probe(f"{family}, non-ancestor restriction",
                  f"mod other {{}} mod m {{ unsafe extern {{ pub(in crate::other) {public}; }} }}",
                  output, later_error="E0742")
        probe("shorthand", "mod m { unsafe extern { pub(self) fn f(); pub(super) static S: u8; } }",
              output)
        probe("enclosing block visibility", "pub unsafe extern { pub fn f(); }",
              output, later_error="E0449")
        probe("restricted enclosing block visibility",
              "mod m { pub(in crate::m) unsafe extern { pub(crate) static X: u8; } }",
              output, later_error="E0449")
        probe("relative path", "mod m { unsafe extern { pub(in m) fn f(); } }",
              output, later_error="relative paths are not supported in visibilities")
        for name, member, error in [
            ("malformed restriction", "pub(foo) static X: u8;", "E0704"),
            ("incomplete path", "pub(in crate::) static X: u8;", "expected identifier"),
            ("duplicate visibility", "pub pub fn f();", "found keyword `pub`"),
            ("safety before visibility", "unsafe pub(crate) static mut X: u8;", "found keyword `pub`"),
            ("late attribute", "pub #[allow(dead_code)] static X: u8;", "not followed by an item"),
            ("raw visibility", "r#pub fn f();", "found keyword `fn`"),
            ("raw qualifier", "pub r#safe fn f();", "not followed by an item"),
            ("missing semicolon", "pub safe fn f()", "found `}`"),
        ]:
            probe(name, f"unsafe extern {{ {member} }}", output, parse_error=error)
        probe_parameters(output)
        probe_foreign_parameter_attrs(output)
        probe_extern_remainders(output)
        probe_lifetime_headers(output, args.cross_targets)
        probe_ranked_predicates(output)
        probe_unranked_predicates(output)
        probe_variadics(output)
        probe_abi_literals(output, args.cross_targets)
        probe_inner_attributes(output)
        probe_foreign_macros(output)
        probe_local_extern(output)


if __name__ == "__main__":
    main()
