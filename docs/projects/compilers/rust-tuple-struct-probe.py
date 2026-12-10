"""Check bounded tuple and unit struct forms against the unchanged #6113 pins."""

import os
from pathlib import Path
import subprocess
import tempfile


RUSTC = ["rustc", "+1.85.0"]
CASES = {
    "decorated fields and commas": ("pub struct T(#[doc = \"field\"] pub(crate) u8, pub (u16,),);", "111"),
    "empty vs named vs unit": ("struct Z(); struct N {} struct U;", "111"),
    "local (outside Lean)": ("fn f() { struct Z(); }", "111"),
    "generic (outside Lean)": ("struct T<X>(X) where X: Copy;", "111"),
    "missing comma": ("struct T(u8 u16);", "000"),
    "named field in tuple": ("struct T(field: u8);", "000"),
    "missing semicolon before item": ("struct T(u8) struct U;", "000"),
    "missing semicolon at module end": ("mod m { struct T() }", "000"),
    "raw keyword is not a declaration": ("r#struct T();", "000"),
    "unresolved type": ("struct T(NotInScope);", "100"),
    "unit const parameter only": ("struct U<const N: usize>;", "111"),
    "unit where only": ("mod m { struct W where u8: Copy; }", "111"),
    "unit both and trailing commas": ("struct U<const N: usize,> where u8: Copy,;", "111"),
    "unit explicit empty clauses": ("struct U<> where;", "111"),
    "unit unused type": ("struct U<T>;", "110"),
    "unit unused lifetime": ("struct U<'a>;", "110"),
    "unit unsatisfied bound": ("struct U where String: Copy;", "110"),
    "unit wrong clause order": ("struct U where u8: Copy <const N: usize>;", "000"),
    "unit missing terminator": ("mod m { struct U<const N: usize> where u8: Copy }", "000"),
    "local generic unit (outside Lean)": ("fn f() { struct U<const N: usize>; }", "111"),
    "generic tuple with where (outside Lean)": ("struct T<const N: usize>(u8) where u8: Copy;", "111"),
}


def run(args, *, cwd, env, source=None):
    return subprocess.run(args, cwd=cwd, env=env, input=source, text=True, capture_output=True)


def require(result):
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout


def main():
    with tempfile.TemporaryDirectory(prefix="rust-tuple-struct-") as directory:
        root = Path(directory)
        env = dict(os.environ)
        env.pop("RUSTC_BOOTSTRAP", None)
        version = require(run(RUSTC + ["-vV"], cwd=root, env=env))
        assert "commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688" in version, version
        print(version, end="")
        for label, (source, expected) in CASES.items():
            observed = ""
            for mode in ["-Zparse-crate-root-only", "-Zno-analysis", "--emit=metadata"]:
                phase_env = env | ({"RUSTC_BOOTSTRAP": "1"} if mode.startswith("-Z") else {})
                result = run(RUSTC + ["--edition=2024", "--crate-type=lib", "-Adead_code",
                    mode, "-o", "probe.rmeta", "-"], cwd=root, env=phase_env, source=source)
                accepted = result.returncode == 0
                observed += str(int(accepted))
                print(label, mode, "accepted" if accepted else result.stderr.splitlines()[0])
            assert observed == expected, (label, expected, observed)

        # The proc-macro gets live compiler trees. syn and proc-macro2 also
        # independently inspect string input; neither is used to generate Lean's expectation.
        (root / "Cargo.toml").write_text('''[package]
name = "tuple_probe"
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
pub fn inspect(input: TokenStream) -> TokenStream {
    let xs: Vec<_> = input.into_iter().collect();
    let [TokenTree::Ident(head), TokenTree::Ident(name), TokenTree::Group(fields),
         TokenTree::Punct(semi), TokenTree::Ident(tail)] = xs.as_slice() else { panic!() };
    assert_eq!((head.to_string(), name.to_string(), tail.to_string()),
               ("struct".into(), "T".into(), "tail".into()));
    assert_eq!(fields.delimiter(), Delimiter::Parenthesis);
    assert_eq!(fields.span_open().source_text().as_deref(), Some("("));
    assert_eq!(fields.span_close().source_text().as_deref(), Some(")"));
    assert_eq!(semi.span().source_text().as_deref(), Some(";"));
    let children: Vec<_> = fields.stream().into_iter().collect();
    assert_eq!(children.len(), 9);
    for index in [5, 8] {
        assert!(matches!(&children[index], TokenTree::Punct(p) if p.as_char() == ','));
    }
    assert_eq!(children[7].span().source_text().as_deref(), Some("(u16,)"));

    let source = fields.span().source_text().unwrap();
    let text = format!("struct T{source};");
    let parsed = syn::parse_str::<syn::ItemStruct>(&text).unwrap();
    let syn::Fields::Unnamed(body) = parsed.fields else { panic!() };
    assert!(parsed.semi_token.is_some());
    assert!(body.unnamed.trailing_punct());
    assert_eq!(body.unnamed.len(), 2);
    assert!(body.unnamed[0].attrs[0].path().is_ident("doc"));
    assert!(matches!(body.unnamed[0].vis, syn::Visibility::Restricted(_)));
    assert!(matches!(body.unnamed[1].vis, syn::Visibility::Public(_)));
    assert!(matches!(body.unnamed[1].ty, syn::Type::Tuple(_)));
    let trees: Vec<_> = text.parse::<proc_macro2::TokenStream>().unwrap().into_iter().collect();
    assert!(matches!(&trees[2], proc_macro2::TokenTree::Group(g)
        if g.delimiter() == proc_macro2::Delimiter::Parenthesis));
    assert!(syn::parse_str::<syn::ItemStruct>("struct T(u8)").is_err());
    assert!(syn::parse_str::<syn::ItemStruct>("struct T(u8 u16);").is_err());
    TokenStream::new()
}

#[proc_macro]
pub fn inspect_unit(input: TokenStream) -> TokenStream {
    let tokens: Vec<_> = input.clone().into_iter().collect();
    let TokenTree::Punct(semi) = tokens.last().unwrap() else { panic!() };
    assert_eq!(semi.span().source_text().as_deref(), Some(";"));
    assert!(!tokens.iter().any(|tree| matches!(tree, TokenTree::Group(_))));
    let parsed = syn::parse::<syn::ItemStruct>(input).unwrap();
    assert!(matches!(parsed.fields, syn::Fields::Unit));
    assert!(parsed.semi_token.is_some());
    assert!(parsed.generics.params.trailing_punct());
    assert!(matches!(parsed.generics.params[0], syn::GenericParam::Const(_)));
    let predicates = parsed.generics.where_clause.unwrap().predicates;
    assert_eq!(predicates.len(), 1);
    assert!(predicates.trailing_punct());
    assert!(syn::parse_str::<syn::ItemStruct>("struct U<const N: usize> where u8: Copy").is_err());
    TokenStream::new()
}
''')
        (root / "tests/check.rs").write_text(
            'tuple_probe::inspect!(struct T(#[doc = "field"] pub(crate) u8, pub (u16,),); tail);\n'
            'tuple_probe::inspect_unit!(struct U<const N: usize,> where u8: Copy,;);\n')
        require(run(["cargo", "+1.85.0", "test", "--offline"], cwd=root, env=env))
        print("live stable proc_macro / syn 2.0.98 / proc-macro2 1.0.107 assertions passed")


if __name__ == "__main__":
    main()
