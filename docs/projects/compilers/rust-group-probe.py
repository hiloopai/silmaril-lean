#!/usr/bin/env python3
"""Probe the pinned Rust 2024 grouping boundary. No linking of consumer code."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


RUSTC = ["rustc", "+1.85.0"]
RUSTC_SHA = "4d91de4e48198da2e33413efdcd9cd2cc0c46688"

MACRO = r'''
use proc_macro::{Delimiter, Spacing, TokenStream, TokenTree};
use syn::parse::Parser;

#[proc_macro]
pub fn check(input: TokenStream) -> TokenStream {
    use TokenTree::*;
    let tokens: Vec<_> = input.clone().into_iter().collect();
    let [Ident(raw), Group(paren), Group(brace), Literal(lit)] = tokens.as_slice() else {
        panic!("wrong top-level shape: {tokens:?}");
    };
    assert_eq!(raw.to_string(), "r#gen");
    assert_eq!(lit.to_string(), "0xffu8");
    assert_eq!(paren.delimiter(), Delimiter::Parenthesis);
    assert_eq!(brace.delimiter(), Delimiter::Brace);
    let children: Vec<_> = paren.stream().into_iter().collect();
    let [Punct(a), Punct(b), Punct(tick), Ident(name), Group(bracket)] = children.as_slice() else {
        panic!("wrong paren shape: {children:?}");
    };
    assert_eq!((a.as_char(), a.spacing()), ('&', Spacing::Joint));
    assert_eq!((b.as_char(), b.spacing()), ('&', Spacing::Alone));
    assert_eq!((tick.as_char(), tick.spacing()), ('\'', Spacing::Joint));
    assert_eq!(name.to_string(), "r#λ");
    assert_eq!(bracket.delimiter(), Delimiter::Bracket);
    let brackets: Vec<_> = bracket.stream().into_iter().collect();
    let [Punct(left), Punct(right)] = brackets.as_slice() else { panic!("wrong bracket shape") };
    assert_eq!((left.as_char(), left.spacing()), ('+', Spacing::Alone));
    assert_eq!((right.as_char(), right.spacing()), ('+', Spacing::Alone));

    let body: proc_macro2::TokenStream = brace.stream().into();
    let (inner, outer) = (|input: syn::parse::ParseStream| {
        Ok((input.call(syn::Attribute::parse_inner)?, input.call(syn::Attribute::parse_outer)?))
    }).parse2(body).unwrap();
    assert_eq!((inner.len(), outer.len()), (2, 2));
    for (attr, expected) in inner.iter().chain(&outer).zip([" α", "a\nb", " β", "z\t\"\\"]) {
        let syn::Meta::NameValue(meta) = &attr.meta else { panic!("missing doc value") };
        assert!(meta.path.is_ident("doc"));
        let syn::Expr::Lit(value) = &meta.value else { panic!("not a literal") };
        let syn::Lit::Str(text) = &value.lit else { panic!("not a string") };
        assert_eq!(text.value(), expected);
    }
    let _converted: proc_macro2::TokenStream = input.into();
    TokenStream::new()
}
'''


def invoke(command, root, env=None):
    return subprocess.run(command, cwd=root, env=env, text=True, capture_output=True)


def require(result):
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout


def main():
    with TemporaryDirectory() as scratch:
        root = Path(scratch)
        version = require(invoke(RUSTC + ["-vV"], root))
        if f"commit-hash: {RUSTC_SHA}\n" not in version:
            raise RuntimeError(version)
        (root / "src").mkdir()
        (root / "Cargo.toml").write_text('''[package]
name = "group-probe"
version = "0.0.0"
edition = "2024"
[lib]
proc-macro = true
[dependencies]
proc-macro2 = "=1.0.107"
syn = { version = "=2.0.98", features = ["full"] }
''')
        # An integration test forces actual proc_macro tokens. A second test
        # crate deliberately uses the pure string lexer outside a macro context.
        (root / "src/lib.rs").write_text(MACRO)
        (root / "tests").mkdir()
        (root / "tests/live.rs").write_bytes('''\ufeff#!/ignored
use group_probe::check;
check!(r#gen (/* ) */ &&'r#λ [+/*separator*/+]) {//! α\r
/*!a\r
b*/ /// β
/**z\t"\\*/} 0xffu8);
'''.encode())
        (root / "tests/string.rs").write_text(r'''
#[test]
fn string_boundary() {
    use proc_macro2::{Spacing, TokenStream, TokenTree};
    let ts: TokenStream = "&'a".parse().unwrap();
    assert!(matches!(ts.into_iter().next(), Some(TokenTree::Punct(p)) if p.spacing() == Spacing::Joint));
    for bad in [")", "([)]", "{"] {
        assert!(bad.parse::<TokenStream>().is_err(), "{bad}");
    }
}
''')
        env = os.environ | {"CARGO_TARGET_DIR": str(root / "target")}
        require(invoke(["cargo", "+1.85.0", "generate-lockfile"], root, env))
        require(invoke(["cargo", "+1.85.0", "check", "--locked", "--test", "live"], root, env))
        metadata = json.loads(require(invoke(["cargo", "+1.85.0", "metadata", "--locked", "--format-version=1"],
                                             root, env)))
        [syn] = [p for p in metadata["packages"] if p["name"] == "syn"]
        vcs = Path(syn["manifest_path"]).with_name(".cargo_vcs_info.json")
        if json.loads(vcs.read_text())["git"]["sha1"] != "71f3808e0dba5a9dc8255ecc1c63a5da8b61b3e4":
            raise RuntimeError("syn source revision does not match #6113")
        require(invoke(["cargo", "+1.85.0", "test", "--locked", "--test", "string"], root, env))
        print("stable proc_macro groups/spacing/doc projection; syn doc payloads; proc-macro2 string divergence: passed")
        for source, diagnostic in [("m!(); )", "unexpected closing delimiter"),
                                   ("m!([)]);", "mismatched closing delimiter"),
                                   ("m!({", "unclosed delimiter")]:
            (root / "bad.rs").write_text(source)
            result = invoke(RUSTC + ["--edition=2024", "--crate-type=lib", "-Zparse-crate-root-only", "bad.rs"],
                            root, os.environ | {"RUSTC_BOOTSTRAP": "1"})
            if not result.returncode or diagnostic not in result.stderr:
                raise RuntimeError(source + "\n" + result.stderr)
            print(f"{source}: root parse rejected ({diagnostic})")


if __name__ == "__main__":
    main()
