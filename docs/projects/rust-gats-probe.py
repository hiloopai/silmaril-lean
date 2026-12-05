#!/usr/bin/env python3
"""Probe selected GAT syntax with Rust 1.85.0 and pinned Syn (requires Cargo)."""
import os
from pathlib import Path
import subprocess
import tempfile

DECL = "#[allow(dead_code)] trait Family<X> where X: Copy { #![allow(dead_code)] #[allow(dead_code)] type Out<'a, Y: Copy, const N: usize>: Copy where Self: 'a, Y: 'a; fn witness(); }"
ASSIGN = "impl<X> Family<X> for S<X> where X: Copy { #[allow(dead_code)] type Out<'a, Y: Copy, const N: usize>=&'a Y where Self: 'a, Y: 'a; fn witness() {} }"


def impl(member):
    return "trait F { type A<'a> where Self: 'a; } struct S; impl F for S { " + member + " }"


CASES = {
    "paired": (DECL + "\nstruct S<X> { value: X }\n" + ASSIGN, "111"),
    "pre-where": (impl("type A<'a> where Self: 'a = &'a u8;"), "111"),
    "dual-where": (impl("type A<'a> where Self: 'a = &'a u8 where Self: 'a;"), "111"),
    "bounds-after-where": ("trait F { type A<'a> where Self: 'a : Copy; }", "000"),
    "required-assignment": (impl("type A<'a> where Self: 'a;"), "100"),
    "impl-colon": (impl("type A<'a>: Copy = &'a u8 where Self: 'a;"), "100"),
    "missing-rhs": (impl("type A<'a> = ; fn later() {}"), "000"),
    "missing-semicolon": (impl("type A<'a> = &'a u8 where Self: 'a"), "000"),
    "double-equals": (impl("type A<'a> == &'a u8;"), "000"),
    "type-param-default": ("trait F { type A<X = u8>; }", "110"),
    "const-param-default": ("trait F { type A<const N: usize = 1>; }", "110"),
    "trait-rhs-default": ("trait F { type A<T>: Copy = u8; }", "110"),
    "inherent": ("struct S; impl S { type A<T> = T; }", "110"),
}

SYN_PROBE = r'''
use syn::{File, Item, ImplItem, TraitItem, GenericParam, Type};
fn parse(name: &str) -> syn::Result<File> {
    syn::parse_str(&std::fs::read_to_string(format!("{name}.rs")).unwrap())
}
fn main() {
    let f = parse("paired").unwrap();
    let [Item::Trait(t), Item::Struct(_), Item::Impl(i)] = &f.items[..] else { panic!("pair") };
    let [TraitItem::Type(a), TraitItem::Fn(_)] = &t.items[..] else { panic!("decl") };
    let [ImplItem::Type(b), ImplItem::Fn(_)] = &i.items[..] else { panic!("assign") };
    for g in [&t.generics, &i.generics] {
        assert_eq!(g.params.len(), 1);
        assert_eq!(g.where_clause.as_ref().unwrap().predicates.len(), 1);
    }
    for g in [&a.generics, &b.generics] {
        let mut ps = g.params.iter();
        assert!(matches!(ps.next(), Some(GenericParam::Lifetime(_))));
        assert!(matches!(ps.next(), Some(GenericParam::Type(t)) if t.bounds.len() == 1));
        assert!(matches!(ps.next(), Some(GenericParam::Const(_))));
        assert!(ps.next().is_none());
        assert_eq!(g.where_clause.as_ref().unwrap().predicates.len(), 2);
    }
    assert_eq!(a.bounds.len(), 1);
    assert!(a.default.is_none());
    assert!(matches!(&b.ty, Type::Reference(_)));
    for name in ["pre-where", "dual-where", "bounds-after-where", "missing-rhs", "missing-semicolon", "double-equals"] {
        assert!(parse(name).is_err(), "{name}");
    }
    for name in ["required-assignment", "impl-colon"] {
        let f = parse(name).unwrap();
        assert!(matches!(&f.items[2], Item::Impl(i) if matches!(&i.items[..], [ImplItem::Verbatim(_)])));
    }
    assert!(parse("trait-rhs-default").is_ok());
    assert!(parse("inherent").is_ok());
    assert!(parse("type-param-default").is_ok());
    assert!(parse("const-param-default").is_ok());
    println!("Syn 2.0.98: typed pair, grammar boundary and verbatim cases passed");
}
'''


def main():
    env = {k: v for k, v in os.environ.items() if k != "RUSTC_BOOTSTRAP"}
    rustc = ["rustc", "+1.85.0"]
    version = subprocess.check_output(rustc + ["-vV"], env=env, text=True)
    assert "commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688" in version
    print(version, end="", flush=True)
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        for name, (source, expected) in CASES.items():
            (path / f"{name}.rs").write_text(source)
            bits = []
            for phase in ["-Zparse-crate-root-only", "-Zno-analysis", "--emit=metadata"]:
                phase_env = dict(env, RUSTC_BOOTSTRAP="1") if phase.startswith("-Z") else env
                run = subprocess.run(rustc + ["--edition=2024", "--crate-type=lib", "-Adead_code", phase, "-"],
                                     cwd=work, env=phase_env, input=source, text=True, capture_output=True)
                bits.append("1" if run.returncode == 0 else "0")
                print(name, phase, (run.stderr.splitlines() or ["accepted"])[0], flush=True)
                if phase == "--emit=metadata":
                    if name in {"pre-where", "dual-where"}:
                        assert "where clause not allowed here" in run.stderr
                    if name in {"trait-rhs-default", "inherent"}:
                        assert "E0658" in run.stderr
            assert "".join(bits) == expected, (name, bits)
        (path / "Cargo.toml").write_text('''[package]
name = "silmaril-gat-probe"
version = "0.0.0"
edition = "2024"
[dependencies]
syn = { version = "=2.0.98", features = ["full"] }
proc-macro2 = "=1.0.107"
''')
        (path / "src").mkdir()
        (path / "src/main.rs").write_text(SYN_PROBE)
        subprocess.run(["cargo", "+1.85.0", "run", "--offline", "--quiet"], cwd=work, env=env, check=True)


if __name__ == "__main__":
    main()
