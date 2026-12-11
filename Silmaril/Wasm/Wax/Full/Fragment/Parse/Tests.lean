module

import Silmaril.Wasm.Wax.Full.Fragment.Parse.Thms
meta import Silmaril.Wasm.Wax.Full.Fragment.Parse.Defs

/-! # Parser commutation regressions

Every program of the fragment corpus `tests/wax/valid` is inlined here. On each one, the
fragment parser and the full parser must commute through the inclusion
(`checkParserAgrees`, proved sound by `checkParserAgrees_sound`), and the converse checker
must pass too. The last check is the known completeness exception: non-ASCII identifiers,
which the full parser accepts and the fragment lexer rejects.

A wider offline run (834 files: this corpus, `tests/wax-full/cases` and the upstream `.wax`
files at `v0.3.0`) is recorded in `docs/projects/wasm/wasm-wax-fragment-inclusion.md`.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment.ParseTests

open Silmaril.Wasm.Wax.Full.Fragment

-- tests/wax/valid/add.wax
def src_add : String := r###"#[export = "add"]
fn add(x: i32, y: i32) -> i32 {
    x + y;
}
"###
#guard checkParserAgrees src_add
#guard checkParserComplete src_add
#guard (parseViaFull src_add).toBool
#guard (Silmaril.Wasm.Wax.parseString src_add).isOk

-- tests/wax/valid/aggregates.wax
def src_aggregates : String := r###"type pt = { x: i32, y: i64 };
type arr = [mut i32];
fn f(r: &?pt) -> &?pt {
  let a: &?pt = null;
  let b = {pt| y: 2, x: 1};
  let c: &pt = {x: 3, y: 4};
  let d = 5 as f64;
  let e = [arr| 1, 2, 3];
  let g = [arr| 0; 10];
  let h = [arr| ..; 10];
  let i = r == a;
  let j = 1 ? a : r;
  let k = 1 ? 2 : 3;
  let (m, n) = (1, 2);
  r;
}
"###
#guard checkParserAgrees src_aggregates
#guard checkParserComplete src_aggregates
#guard (parseViaFull src_aggregates).toBool
#guard (Silmaril.Wasm.Wax.parseString src_aggregates).isOk

-- tests/wax/valid/branches.wax
def src_branches : String := r###"fn f(x: i32) -> i32 {
    'outer: do {
        'inner: do {
            br_table ['inner, 'outer, else 'inner] x;
        }
        br_if 'outer x;
        if x { br 'outer; }
    }
    'res: do i32 {
        if x => i32 { br 'res 4; } else { 5; }
    };
}
fn g(x: i32) -> i32 {
    'top: loop {
        x = x - 1;
        br_if 'top x >s 0;
    }
    become f(x);
}
fn h() 'fl: {
    br 'fl;
}
"###
#guard checkParserAgrees src_branches
#guard checkParserComplete src_branches
#guard (parseViaFull src_branches).toBool
#guard (Silmaril.Wasm.Wax.parseString src_branches).isOk

-- tests/wax/valid/control.wax
def src_control : String := r###"type point = { x: mut i32, y: i64 };
type bytes = [mut i8];
const K: i32 = 7;
let g: i64 = 0;
fn f(a: i32, b: i32) -> i32 {
    let c = -a;
    let d: f64 = -1.5;
    let e = !a;
    let h = a <s b;
    if a == 0 { return 5; }
    if a != b => i32 { 1; } else { 2; }
    _ = c;
    c += 0x10;
    g = 5_000_000_000;
    'l: while a <u b : (a += 1) { br_if 'l a >s 3; }
    'b: do { br 'b; }
    loop { nop; }
    let q = do i32 { 3; };
    f(q, K);
    drop_me();
    unreachable;
}
fn drop_me() {}
fn s(p: &point, a: &bytes, i: i32) -> i32 {
    p.x = p.x + 1;
    a[i] = 3;
    p.y as i32 + a[i] as i32_s + a.length() + (i as &i31) as i32_u;
}
fn n(r: &?point) -> i32 { !r; }
fn m() -> &point { {point| x: 1, y: 2}; }
"###
#guard checkParserAgrees src_control
#guard checkParserComplete src_control
#guard (parseViaFull src_control).toBool
#guard (Silmaril.Wasm.Wax.parseString src_control).isOk

-- tests/wax/valid/conversions.wax
def src_conversions : String := r###"fn f(a: f32, b: f64, c: i32, d: i64) {
  _ = a as i32_s; _ = a as i32_s_strict; _ = b as i64_u; _ = c as f32_s; _ = d as f64_u;
  _ = c as i64_s; _ = d as i32; _ = a as f64; _ = b as f32; _ = a.to_bits(); _ = c.from_bits();
  _ = -a; _ = -d; _ = a.abs(); _ = c.clz(); _ = c.rotl(3); _ = a.min(a); _ = -5; _ = -(5);
}
"###
#guard checkParserAgrees src_conversions
#guard checkParserComplete src_conversions
#guard (parseViaFull src_conversions).toBool
#guard (Silmaril.Wasm.Wax.parseString src_conversions).isOk

-- tests/wax/valid/imports.wax
def src_imports : String := r###"import "env" {
    fn log(x: i32);
    #[import = "base_value"]
    const base: i32;
    #[export = "reexported"]
    let counter: i64;
}
import "env" fn trace(x: i32) -> i32;
type alias_t = i32;
let g: alias_t = 0;
#[export = "run"]
#[export = "run2"]
fn run(a: alias_t) {
    log(base);
    _ = trace(a);
    g = 1;
    counter = counter + 1;
}
"###
#guard checkParserAgrees src_imports
#guard checkParserComplete src_imports
#guard (parseViaFull src_imports).toBool
#guard (Silmaril.Wasm.Wax.parseString src_imports).isOk

-- tests/wax/valid/inference.wax
def src_inference : String := r###"type pt = { x: i32, y: i64 };
fn g() -> i32 { 1; }
fn f(c: i32) -> i64 {
  let b = {pt| y: 2, x: g()};
  let x = if c { 1; } else { 2; };
  let y: i64 = if c { 1; } else { 2; };

  let w = 'm: do { if c { br 'm 9; } 10; };
  let v = (1 : i64);

  x as i64_s;
}
"###
#guard checkParserAgrees src_inference
#guard checkParserComplete src_inference
#guard (parseViaFull src_inference).toBool
#guard (Silmaril.Wasm.Wax.parseString src_inference).isOk

-- tests/wax/valid/list_sum.wax
def src_list_sum : String := r###"type list = { value: i32, next: &?list };

#[export = "sum"]
fn sum(l: &?list) -> i32 {
    let total: i32 = 0;
    while l is &list {
        total += l.value;
        l = l.next;
    }
    total;
}
"###
#guard checkParserAgrees src_list_sum
#guard checkParserComplete src_list_sum
#guard (parseViaFull src_list_sum).toBool
#guard (Silmaril.Wasm.Wax.parseString src_list_sum).isOk

-- tests/wax/valid/module_fields.wax
def src_module_fields : String := r###"type bin = fn(i32, i32) -> i32;
type pt = { x: i32 };
#[export = "G"]
const G: i32 = 1;
#[export]
fn a(x: i32, y: i32) -> i32 { x; }
fn b() {}
#[export = "bb"]
fn c(x: i32, y: i32) -> i32 { let x = 3; let x: i64 = 4; do { let z = 1; } do { let z = 2.0; } y; }
import "env" fn log(x: i32);
#[start]
fn s() { log(1); }
"###
#guard checkParserAgrees src_module_fields
#guard checkParserComplete src_module_fields
#guard (parseViaFull src_module_fields).toBool
#guard (Silmaril.Wasm.Wax.parseString src_module_fields).isOk

-- tests/wax/valid/multivalue.wax
def src_multivalue : String := r###"fn divmod(a: i32, b: i32) -> (i32, i32) {
    a /s b;
    a %s b;
}
fn use_it() -> i32 {
    let (q, r) = divmod(17, 5);
    let (n: i64, _) = (1, 2);
    let y = (q := 3) + 1;
    let p = 1 ? q : r;
    q + r + y + p;
}
"###
#guard checkParserAgrees src_multivalue
#guard checkParserComplete src_multivalue
#guard (parseViaFull src_multivalue).toBool
#guard (Silmaril.Wasm.Wax.parseString src_multivalue).isOk

-- tests/wax/valid/numeric.wax
def src_numeric : String := r###"const big = 5_000_000_000;
const f = 3.14;
const hf: f32 = 0x1.5p10;
const ninf: f64 = -inf;
const qnan: f32 = nan;
const pnan: f64 = nan:0x4;
const ch = '\u{1F600}';
const mx: i32 = 0xFFFF_FFFF;
#[export = "arith"]
fn arith(a: i64, b: i64) -> i64 {
    let c = a * b + 3 - (a /s 2) %s 1;
    c;
}
"###
#guard checkParserAgrees src_numeric
#guard checkParserComplete src_numeric
#guard (parseViaFull src_numeric).toBool
#guard (Silmaril.Wasm.Wax.parseString src_numeric).isOk

-- tests/wax/valid/numeric2.wax
def src_numeric2 : String := r###"fn bits(a: i32, b: i32) -> i32 {
    (a & b) | (a ^ b) << 2 >>u 1 >>s 1;
}
fn cmp(x: f64, y: f64) -> i32 {
    (x < y) + (x <= y) + (x > y) + (x >= y) + (x == y) + (x != y);
}
fn ucmp(x: i64, y: i64) -> i32 {
    (x <u y) + (x <=s y) + (x >u y) + (x >=u y) + !x;
}
fn fl(x: f32, y: f32) -> f32 {
    x / y - x.sqrt() * x.copysign(y) + x.max(y).floor().ceil().nearest().trunc();
}
fn ints(x: i64) -> i64 {
    x.clz() + x.ctz() + x.popcnt() + x.extend8_s() + x.extend16_s() + x.rotr(x) + x /u 3 + x %u 5;
}
"###
#guard checkParserAgrees src_numeric2
#guard checkParserComplete src_numeric2
#guard (parseViaFull src_numeric2).toBool
#guard (Silmaril.Wasm.Wax.parseString src_numeric2).isOk

-- tests/wax/valid/refs.wax
def src_refs : String := r###"type a = open { x: mut i32 };
type b : a = { x: mut i32 };
type c = open { v: i16 };
type d : c = { v: i16, w: &?d };
rec {
  type even = { odd: &?odd };
  type odd = { even: &?even };
}
type ints = [i32];
fn f(r: &?any, s: &?a, t: &?d) -> i32 {
    let k = r is &b;
    let n = r is &?a;
    let m = (r as &?b) == s;
    let v = t!.v as i32_s + t!.v as i32_u;
    let w = t!.w;
    let e: &?even = null;
    let x = e!.odd;
    let i: &i31 = 3 as &i31;
    let j = i as i32_s;
    let u = r as i64_u;
    s!.x = 5;
    k + n + m + v + j;
}
"###
#guard checkParserAgrees src_refs
#guard checkParserComplete src_refs
#guard (parseViaFull src_refs).toBool
#guard (Silmaril.Wasm.Wax.parseString src_refs).isOk

-- tests/wax/valid/string_equal.wax
def src_string_equal : String := r###"// caml_string_equal, as decompiled by wax in the Tarides announcement (2026-11-26).
type bytes = [mut i8];

#[export]
fn caml_string_equal(p1: &eq, p2: &eq) -> &eq {
    if p1 == p2 {
        return 1 as &i31;
    }
    let s1 = p1 as &bytes;
    let s2 = p2 as &bytes;
    let len = s1.length();
    if len != s2.length() {
        return 0 as &i31;
    }
    let i = 0;
    while i <s len : (i += 1) {
        if s1[i] as i32_u != s2[i] as i32_u {
            return 0 as &i31;
        }
    }
    1 as &i31;
}
"###
#guard checkParserAgrees src_string_equal
#guard checkParserComplete src_string_equal
#guard (parseViaFull src_string_equal).toBool
#guard (Silmaril.Wasm.Wax.parseString src_string_equal).isOk

/-- Completeness needs ASCII identifiers: the full parser accepts this, the fragment does not. -/
def src_unicodeIdent : String := "fn café() {}"
#guard checkParserAgrees src_unicodeIdent
#guard !checkParserComplete src_unicodeIdent

end Silmaril.Wasm.Wax.Full.Fragment.ParseTests
