"""Probe #6113 Rust phase and public syntax boundaries for ordered associated items."""

import os
from pathlib import Path
import subprocess
import tempfile


RUSTC = ["rustc", "+1.85.0"]
PHASES = ["-Zparse-crate-root-only", "-Zno-analysis", "--emit=metadata"]
CASES = [
    ("mixed trait and impl", "trait T { fn f(); type A; fn g() {} } struct S; "
        "impl T for S { fn f() {} type A = u8; fn g() {} }", "111", None),
    ("generic supported heads", "trait T<X> { type A; } struct S<X>(X); "
        "impl<X> T<X> for S<X> { type A = X; }", "111", None),
    ("trait default", "trait T { type A = u8; }", "110", "error[E0658]"),
    ("inherent type", "struct S; impl S { type A = u8; }", "110", "error[E0658]"),
    ("impl missing definition", "trait T { type A; } struct S; impl T for S { type A; }",
        "100", "associated type in `impl` without body"),
    ("visibility", "trait T { pub type A; }", "100", "error[E0449]"),
    ("missing terminator", "trait T { type A }", "000", None),
    ("missing rhs", "struct S; impl T for S { type A = ; }", "000", None),
    ("stable bound outside scope", "trait T { type A: Copy; }", "111", None),
    ("stable GAT outside scope", "trait T { type A<X>; } struct S; impl T for S { type A<X> = X; }", "111", None),
    ("all delimiters in trait", "macro_rules! m { () => {} } "
        "trait T { m!(); fn f(); type A; m![]; m!{} }", "111", None),
    ("invocations in trait impl", "macro_rules! m { () => {} } trait T { fn f(); type A; } "
        "struct S; impl T for S { fn f() {} m![]; type A = u8; m!{} }", "111", None),
    ("invocations in inherent impl", "macro_rules! m { () => {} } struct S; "
        "impl S { m!{} fn f() {} m!(); m![]; }", "111", None),
    ("missing paren semicolon", "trait T { m!() }", "000", "must be delimited with braces"),
    ("missing bracket semicolon", "struct S; impl S { m![] }", "000", "must be delimited with braces"),
    ("extra brace semicolon", "struct S; impl S { m!{}; }", "000", "non-item in item list"),
    ("definition in trait", "trait T { macro_rules! m { () => {} } }", "000", "macro definition is not supported"),
    ("committed fn head", "trait T { fn!{} }", "000", "expected identifier"),
    ("committed type head", "trait T { type!{} }", "000", "expected identifier"),
    ("unresolved macro is syntax", "trait T { m!{} }", "100", "cannot find macro"),
    ("required, default and defined constants", "macro_rules! m { () => {} } "
        "trait T { #[allow(dead_code)] const N: u8; m!{} const D: u8 = 7; fn f(); type A; } "
        "struct S; impl T for S { const N: u8 = 42; fn f() {} type A = u8; } "
        "impl S { pub const N: u8 = 1; }", "111", None),
    ("impl constant without initializer", "trait T { const N: u8; } struct S; "
        "impl T for S { const N: u8; }", "100", "associated constant in `impl` without body"),
    ("inherent constant without initializer", "struct S; impl S { const N: u8; }", "100",
        "associated constant in `impl` without body"),
    ("visibility on trait constant", "trait T { pub const N: u8; }", "100", "E0449"),
    ("visibility on trait impl constant", "trait T { const N: u8; } struct S; "
        "impl T for S { pub const N: u8 = 1; }", "100", "E0449"),
    ("missing const colon", "trait T { const N u8; }", "000", "found `u8`"),
    ("colon is not path separator", "trait T { const N:::std::primitive::u8; }", "000", "invalid path separator"),
    ("colon adjacent to type punctuation", "trait T { const N:&'static u8; }", "111", None),
    ("missing constant expression", "trait T { const N: u8 = ; }", "000", "expected expression"),
    ("missing constant semicolon", "trait T { const N: u8 = 1 }", "000", "found `}`"),
    ("richer stable initializers excluded", "trait T { const A: u8 = 1u8; const B: u8 = 1 + 2; "
        "const C: u8 = (1); }", "111", None),
    ("committed const head", "trait T { const!{} }", "000", "expected identifier"),
    ("const fn in trait", "trait T { const fn f(); }", "100", "E0379"),
    ("const fn in trait impl", "trait T { fn f(); } struct S; "
        "impl T for S { const fn f() {} }", "100", "E0379"),
    ("const fn in inherent impl excluded", "struct S; impl S { pub const fn f() {} }", "111", None),
]


def public_shapes(root, env):
    (root / "Cargo.toml").write_text('''[package]
name = "associated_probe"
version = "0.0.0"
edition = "2024"
[lib]
proc-macro = true
[dependencies]
syn = { version = "=2.0.98", features = ["full"] }
proc-macro2 = "=1.0.107"
''')
    (root / "src").mkdir()
    (root / "tests").mkdir()
    (root / "src/lib.rs").write_text(r'''
use proc_macro::{Delimiter, TokenStream, TokenTree};

#[proc_macro]
pub fn check(input: TokenStream) -> TokenStream {
    let xs: Vec<_> = input.clone().into_iter().collect();
    let [TokenTree::Group(g), TokenTree::Group(h)] = xs.as_slice() else { panic!() };
    for group in [g, h] {
        assert_eq!(group.delimiter(), Delimiter::Brace);
        assert_eq!(group.span_close().source_text().as_deref(), Some("}"));
    }
    let tr = g.stream();
    let im = h.stream();
    let body = |ts: TokenStream| ts.into_iter().find_map(|t| match t {
        TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => Some(g.stream()),
        _ => None,
    }).unwrap();
    assert!(body(tr.clone()).into_iter().any(|t| t.span().source_text().as_deref() == Some(";")));
    assert!(body(im.clone()).into_iter().any(|t| t.span().source_text().as_deref() == Some("=")));
    let tr: syn::ItemTrait = syn::parse(tr).unwrap();
    let im: syn::ItemImpl = syn::parse(im).unwrap();
    assert!(matches!(tr.items.as_slice(), [syn::TraitItem::Fn(_), syn::TraitItem::Type(t), syn::TraitItem::Fn(_)]
        if t.ident == "A" && t.default.is_none()));
    assert!(matches!(im.items.as_slice(), [syn::ImplItem::Fn(_), syn::ImplItem::Type(t), syn::ImplItem::Fn(_)]
        if t.ident == "A" && matches!(t.ty, syn::Type::Path(_))));
    let fallback: proc_macro2::TokenStream = "type A = u8;".parse().unwrap();
    assert!(syn::parse2::<syn::ImplItemType>(fallback).is_ok());
    assert!(syn::parse_str::<syn::TraitItemType>("type A").is_err());
    TokenStream::new()
}

#[proc_macro]
pub fn check_macros(input: TokenStream) -> TokenStream {
    let raw: Vec<_> = input.clone().into_iter().collect();
    let TokenTree::Group(body) = raw.last().unwrap() else { panic!() };
    let ts: Vec<_> = body.stream().into_iter().collect();
    for (index, delim, open, close) in [(2, Delimiter::Parenthesis, "(", ")"),
            (6, Delimiter::Bracket, "[", "]"), (10, Delimiter::Brace, "{", "}")] {
        let TokenTree::Group(g) = &ts[index] else { panic!() };
        assert_eq!(g.delimiter(), delim);
        assert_eq!(g.span_open().source_text().as_deref(), Some(open));
        assert_eq!(g.span_close().source_text().as_deref(), Some(close));
        if delim != Delimiter::Brace {
            assert_eq!(ts[index + 1].span().source_text().as_deref(), Some(";"));
        }
    }
    let tr: syn::ItemTrait = syn::parse(input).unwrap();
    let [syn::TraitItem::Macro(p), syn::TraitItem::Macro(b), syn::TraitItem::Macro(c),
        syn::TraitItem::Type(_), syn::TraitItem::Fn(_)] = tr.items.as_slice() else { panic!() };
    assert!(matches!(p.mac.delimiter, syn::MacroDelimiter::Paren(_)) && p.semi_token.is_some());
    assert!(matches!(b.mac.delimiter, syn::MacroDelimiter::Bracket(_)) && b.semi_token.is_some());
    assert!(matches!(c.mac.delimiter, syn::MacroDelimiter::Brace(_)) && c.semi_token.is_none());
    let im = syn::parse_str::<syn::ItemImpl>("impl S { m![]; m!{} fn f() {} }").unwrap();
    assert!(matches!(im.items.as_slice(), [syn::ImplItem::Macro(_), syn::ImplItem::Macro(_), syn::ImplItem::Fn(_)]));
    assert!(syn::parse_str::<syn::ItemTrait>("trait T { m!() }").is_err());
    TokenStream::new()
}

#[proc_macro]
pub fn check_consts(input: TokenStream) -> TokenStream {
    let TokenTree::Group(body) = input.clone().into_iter().last().unwrap() else { panic!() };
    let ts: Vec<_> = body.stream().into_iter().collect();
    for (index, spelling) in [(2, ":"), (4, ";"), (7, ":"), (9, "="), (10, "42"), (11, ";")] {
        assert_eq!(ts[index].span().source_text().as_deref(), Some(spelling));
    }
    assert!(matches!(ts[10], TokenTree::Literal(_)));
    let tr: syn::ItemTrait = syn::parse(input).unwrap();
    let [syn::TraitItem::Const(n), syn::TraitItem::Const(d), syn::TraitItem::Fn(_)] = tr.items.as_slice()
        else { panic!() };
    assert!(n.default.is_none());
    let Some((_, syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(i), .. }))) = &d.default else { panic!() };
    assert_eq!(i.base10_digits(), "42");
    assert_eq!(i.suffix(), "");
    for source in ["impl T for S { const N: u8 = 1; }", "impl S { pub const N: u8 = 1; }"] {
        let im = syn::parse_str::<syn::ItemImpl>(source).unwrap();
        assert!(matches!(im.items.as_slice(), [syn::ImplItem::Const(_)]));
    }
    let im = syn::parse_str::<syn::ItemImpl>("impl S { pub const fn f() {} }").unwrap();
    assert!(matches!(im.items.as_slice(), [syn::ImplItem::Fn(f)] if f.sig.constness.is_some()));
    TokenStream::new()
}
''')
    (root / "tests/check.rs").write_text('''associated_probe::check!(
        {trait T { fn f(); type A; fn g() {} }}
        {impl T for S { fn f() {} type A = u8; fn g() {} }}
    );
    associated_probe::check_macros!(trait T { m!(a); m![b]; m!{c} type A; fn f(); });
    associated_probe::check_consts!(trait T { const N: u8; const D: u8 = 42; fn f(); });
''')
    result = subprocess.run(["cargo", "+1.85.0", "test", "--offline"], text=True, capture_output=True,
        env=env, cwd=root)
    assert result.returncode == 0, result.stdout + result.stderr
    print("live stable proc_macro and pinned syn/proc-macro2 assertions passed")


def main():
    env = dict(os.environ)
    env.pop("RUSTC_BOOTSTRAP", None)
    version = subprocess.check_output(RUSTC + ["-vV"], text=True, env=env)
    assert "commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688" in version, version
    print(version, end="")
    with tempfile.TemporaryDirectory(prefix="rust-associated-items-") as cwd:
        for name, source, expected, metadata_diagnostic in CASES:
            observed = ""
            for phase in PHASES:
                phase_env = env | ({"RUSTC_BOOTSTRAP": "1"} if phase.startswith("-Z") else {})
                result = subprocess.run(RUSTC + ["--edition=2024", "--crate-type=lib", "-Adead_code",
                    phase, "-o", "probe.rmeta", "-"], input=source, text=True, capture_output=True,
                    env=phase_env, cwd=cwd)
                accepted = result.returncode == 0
                observed += str(int(accepted))
                print(name, phase, "accepted" if accepted else result.stderr.splitlines()[0])
                if phase == "--emit=metadata" and metadata_diagnostic is not None:
                    assert metadata_diagnostic in result.stderr, result.stderr
            assert observed == expected, (name, expected, observed)
        public_shapes(Path(cwd), env)


if __name__ == "__main__":
    main()
