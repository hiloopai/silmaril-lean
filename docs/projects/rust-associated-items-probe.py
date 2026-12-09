"""Probe #6113 Rust phase and public syntax boundaries for ordered associated items."""

import os
from pathlib import Path
import subprocess
import tempfile


RUSTC = ["rustc", "+1.85.0"]
PHASES = ["-Zparse-crate-root-only", "-Zno-analysis", "--emit=metadata"]
GENERALIZED_FILE = (
    "#![a] #[b] struct S; trait Tr { type T; fn f(); } #[c] pub mod m { #![d] struct U; "
    "#[e] impl crate::Tr for &U { type T = U; fn f() {} } mod n { #![g] use crate::S; "
    "trait K { const N: S; } struct V; } mod q; } impl Tr for &S { type T = S; fn f() {} } struct W;  "
)
STABLE_FILE = GENERALIZED_FILE.replace("mod q;", "mod q {}")
for attr in "abcdeg":
    STABLE_FILE = STABLE_FILE.replace(f"[{attr}]", "[allow(dead_code)]")

CASES = [
    ("exact generalized file shape", GENERALIZED_FILE, "100", "E0583"),
    ("generalized file with built-in attributes and inline q", STABLE_FILE, "111", None),
    ("malformed selected item inside a module", "mod a { impl Tr for &S { type A = } fn z() {} }",
        "000", "expected type"),
    ("OPEN foreign type", 'unsafe extern "C" { type Opaque; }', "110", "error[E0658]"),
    ("OPEN auto trait", "pub auto trait Marker {}", "110", "error[E0658]"),
    ("OPEN trait alias", "pub trait Alias = Copy;", "110", "error[E0658]"),
    ("OPEN negative impl", "pub struct S; impl !Send for S {}", "110", "error[E0658]"),
    ("OPEN let chain (expression)", "fn f(x: Option<u8>, y: bool) { if let Some(_) = x && y {} }",
        "110", "error[E0658]"),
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
    ("written empty trait and impl clauses", "trait T where { fn f(); } struct S; "
        "impl T for S where { fn f() {} } impl S where { fn f() {} }", "111", None),
    ("generic angle probe rolls back", "trait T<X> {} struct S<X>(X); "
        "impl<X> T<X> for S<X> where X: Copy {}", "111", None),
    ("impl missing for target committed", "trait T {} impl T for {}", "000", "expected type"),
    ("inherent where committed", "struct S; impl S where S {}", "000", "found `{`"),
    ("trait impl where committed", "trait T {} struct S; impl T for S where S {}", "000", "found `{`"),
    ("trait where committed", "trait T where T {}", "000", "found `{`"),
    ("function declaration in trait impl", "trait T { fn f(); } struct S; impl T for S { fn f(); }",
        "100", "associated function in `impl` without body"),
    ("function declaration in inherent impl", "struct S; impl S { fn f(); }",
        "100", "associated function in `impl` without body"),
    ("pinned rooted inherent resolution", "struct S; impl ::S {}", "100", "E0412"),
    ("pinned crate inherent", "struct S; impl crate::S {}", "111", None),
    ("pinned rooted trait", "extern crate self as pkg; pub trait Tr {} struct S; impl ::pkg::Tr for S {}",
        "111", None),
    ("pinned crate self target", "trait Tr {} struct S; impl Tr for crate::S {}", "111", None),
    ("stable non-path trait impl self", "trait Tr {} struct S; impl Tr for &S {}", "111", None),
    ("non-path inherent metadata rejection", "struct S; impl &S {}", "110", "E0390"),
    ("non-path trait side parse rejection", "trait Tr {} struct S; impl &Tr for S {}", "000",
        "expected a trait, found type"),
    ("stable qualified trait impl self", "trait A { type B; } struct S; impl A for S { type B = S; } "
        "trait Tr {} impl Tr for <S as A>::B {}", "111", None),
    ("qualified inherent metadata rejection", "trait A { type B; } struct S; impl A for S { type B = S; } "
        "impl <S as A>::B {}", "110", "E0118"),
    ("qualified trait side parse rejection", "trait A { type B; } struct S; impl A for S { type B = S; } "
        "impl <S as A>::B for S {}", "000", "expected a trait, found type"),
    ("rooted after angles", "struct S<T>(T); impl<T> ::pkg::S<T> {}", "100", "E0433"),
    ("resolved absolute inherent root", "extern crate self as pkg; pub struct S; impl ::pkg::S {}", "111", None),
    ("self keyword in both positions", "mod m { struct S; trait T {} impl self::T for self::S {} impl self::S {} }",
        "111", None),
    ("self parent and repeated parents", "struct S; mod a { mod m { pub trait T {} } mod b { "
        "impl self::super::m::T for super::super::S {} impl super::super::S {} } }", "111", None),
    ("rooted trait impl with members", "extern crate self as pkg; pub trait Tr { type A; fn f(); } "
        "struct S; impl ::pkg::Tr for crate::S { type A = u8; fn f() {} }", "111", None),
    ("rooted inherent visibility", "struct S; impl crate::S { pub const N: u8 = 1; }", "111", None),
    ("bare module keyword", "impl crate {}", "100", "E0573"),
    ("keyword in path interior", "mod m {} impl m::crate::S {}", "100", "only be used in start position"),
    ("parent keyword in path interior", "mod m {} impl m::super::S {}", "100", "only be used in start position"),
    ("absolute root before keyword", "impl ::crate::S {}", "100", "global paths cannot start with `crate`"),
    ("absolute root before Self", "impl ::Self {}", "100", "global paths cannot start with `Self`"),
    ("Self not impl self", "impl Self {}", "110", "`Self` is not valid in the self type"),
    ("Self not impl trait", "struct S; impl Self for S {}", "100", "E0411"),
    ("crate not parent prefix", "impl crate::super::S {}", "100", "only be used in start position"),
    ("parent not self prefix", "mod m { impl super::self::S {} }", "100", "only be used in start position"),
    ("dollar crate excluded", "impl $crate::S {}", "000", "expected type, found `$`"),
    ("malformed rooted target", "trait Tr {} impl crate::Tr for {}", "000", "expected type"),
    ("malformed rooted where", "struct S; impl crate::S where S {}", "000", "found `{`"),
    ("pre-existing angle arguments", "struct S<T>(T); impl crate::S<u8> {}", "111", None),
    ("mixed reference impl body", "macro_rules! m { () => {} } trait Tr { type A; fn f(); const N: u8; } "
        "struct S; impl Tr for &S { type A = u8; fn f() {} m!{} const N: u8 = 1; }", "111", None),
    *[(f"stable reference self {target}", "trait Tr { type A; fn f(); } struct S; "
        f"impl Tr for {target} {{ type A = u8; fn f() {{}} }}", "111", None)
        for target in ("&mut S", "&'static S", "&'static mut S", "&&S", "&'static mut &crate::S", "&'_ S")],
    ("unresolved written lifetime", "trait Tr {} struct S; impl Tr for &'a S {}", "100", "E0261"),
    ("generic header reference excluded", "trait Tr {} struct S; impl<'a> Tr for &'a S {}", "111", None),
    ("compound pointee outside selected slice", "trait Tr {} struct S; impl Tr for &[S] {}", "111", None),
    ("angle pointee outside selected slice", "trait Tr {} struct S<T>(T); impl Tr for &S<u8> {}", "111", None),
    ("malformed reference target", "trait Tr {} impl Tr for & {}", "000", "expected type"),
    ("malformed where after reference target", "trait Tr {} struct S; impl Tr for &S where S {}", "000", "found `{`"),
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
use proc_macro::{Delimiter, Spacing, TokenStream, TokenTree};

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

#[proc_macro]
pub fn check_rooted_impl(input: TokenStream) -> TokenStream {
    let ts: Vec<_> = input.clone().into_iter().collect();
    for i in [1, 2, 4, 5, 9, 10] {
        let TokenTree::Punct(p) = &ts[i] else { panic!() };
        assert_eq!(p.as_char(), ':');
        assert_eq!(p.span().source_text().as_deref(), Some(":"));
        assert_eq!(p.spacing(), if [1, 4, 9].contains(&i) { Spacing::Joint } else { Spacing::Alone });
    }
    let im: syn::ItemImpl = syn::parse(input).unwrap();
    let Some((None, tr, _)) = im.trait_ else { panic!() };
    assert!(tr.leading_colon.is_some());
    assert_eq!(tr.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>(), ["pkg", "Tr"]);
    let syn::Type::Path(target) = *im.self_ty else { panic!() };
    assert!(target.qself.is_none() && target.path.leading_colon.is_none());
    assert_eq!(target.path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>(), ["crate", "S"]);
    assert!(tr.segments.iter().chain(target.path.segments.iter()).all(|s| s.arguments.is_none()));
    assert!(matches!(im.items.as_slice(), [syn::ImplItem::Type(_)]));
    TokenStream::new()
}

#[proc_macro]
pub fn check_reference_impl(input: TokenStream) -> TokenStream {
    let ts: Vec<_> = input.clone().into_iter().collect();
    for (index, spelling) in [(3, "&"), (4, "'static"), (5, "'static"), (6, "mut"), (7, "&"), (8, "crate")] {
        assert_eq!(ts[index].span().source_text().as_deref(), Some(spelling));
    }
    assert!(matches!(&ts[4], TokenTree::Punct(p) if p.as_char() == '\'' && p.spacing() == Spacing::Joint));
    assert!(matches!(&ts[5], TokenTree::Ident(i) if i.to_string() == "static"));
    let im: syn::ItemImpl = syn::parse(input).unwrap();
    let Some((None, tr, _)) = im.trait_ else { panic!() };
    assert!(tr.is_ident("Tr") && im.generics.params.is_empty() && im.generics.where_clause.is_none());
    let syn::Type::Reference(outer) = *im.self_ty else { panic!() };
    assert_eq!(outer.lifetime.unwrap().ident, "static");
    assert!(outer.mutability.is_some());
    let syn::Type::Reference(inner) = *outer.elem else { panic!() };
    assert!(inner.lifetime.is_none() && inner.mutability.is_none());
    let syn::Type::Path(target) = *inner.elem else { panic!() };
    assert!(target.qself.is_none());
    assert_eq!(target.path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>(), ["crate", "S"]);
    assert!(matches!(im.items.as_slice(), [syn::ImplItem::Type(_), syn::ImplItem::Fn(_)]));
    TokenStream::new()
}

#[proc_macro]
pub fn check_generalized_file(input: TokenStream) -> TokenStream {
    assert!(input.clone().into_iter().any(|tree| match tree {
        TokenTree::Group(g) => g.span().source_text().is_some_and(|text| text.starts_with("{ #![d]")),
        _ => false,
    }));
    let file: syn::File = syn::parse(input).unwrap();
    assert!(file.attrs[0].path().is_ident("a"));
    let [syn::Item::Struct(s), syn::Item::Trait(tr), syn::Item::Mod(m), syn::Item::Impl(im), syn::Item::Struct(w)] =
        file.items.as_slice() else { panic!() };
    assert!(s.ident == "S" && w.ident == "W" && tr.ident == "Tr" && m.ident == "m");
    assert!(matches!(tr.items.as_slice(), [syn::TraitItem::Type(_), syn::TraitItem::Fn(_)]));
    assert!(matches!(im.self_ty.as_ref(), syn::Type::Reference(_)));
    assert!(matches!(im.items.as_slice(), [syn::ImplItem::Type(_), syn::ImplItem::Fn(_)]));
    assert!(m.attrs.iter().any(|a| a.path().is_ident("d") && matches!(a.style, syn::AttrStyle::Inner(_))));
    let [syn::Item::Struct(u), syn::Item::Impl(imp), syn::Item::Mod(n), syn::Item::Mod(q)] =
        m.content.as_ref().unwrap().1.as_slice() else { panic!() };
    assert!(u.ident == "U" && q.ident == "q" && q.content.is_none() && q.semi.is_some());
    assert!(matches!(imp.self_ty.as_ref(), syn::Type::Reference(_)));
    assert!(matches!(n.content.as_ref().unwrap().1.as_slice(), [syn::Item::Use(_), syn::Item::Trait(k),
        syn::Item::Struct(_)] if matches!(k.items.as_slice(), [syn::TraitItem::Const(_)])));
    TokenStream::new()
}
''')
    (root / "tests/check.rs").write_text('''associated_probe::check!(
        {trait T { fn f(); type A; fn g() {} }}
        {impl T for S { fn f() {} type A = u8; fn g() {} }}
    );
    associated_probe::check_macros!(trait T { m!(a); m![b]; m!{c} type A; fn f(); });
    associated_probe::check_consts!(trait T { const N: u8; const D: u8 = 42; fn f(); });
    associated_probe::check_rooted_impl!(impl ::pkg::Tr for crate::S { type A = u8; });
    associated_probe::check_reference_impl!(impl Tr for &'static mut &crate::S { type A = u8; fn f() {} });
''' + f"associated_probe::check_generalized_file!({GENERALIZED_FILE});\n")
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
