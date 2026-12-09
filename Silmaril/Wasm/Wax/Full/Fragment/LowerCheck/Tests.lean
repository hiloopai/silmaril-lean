module

import Silmaril.Wasm.Wax.Full.Fragment.LowerCheck.Thms
meta import Silmaril.Wasm.Wax.Full.Fragment.LowerCheck.Defs

/-! # Lowering commutation regressions (per source)

Every `tests/wax/valid` program in the common profile (`inProfileModule`) that the fragment
lowers and validates is checked end to end by `checkSourceLower`, which is proved sound
(`checkSourceLower_sound`). These are instances, not a universal law.

The last check is a regression for a discrepancy this check found in #7730: an `if` whose
branches both `return` got an empty block type, while upstream `wax` 0.3.0 and the fragment give
`(result i32)`. It was fixed in #7730 as merged (`f0cbbde6`).
-/

namespace Silmaril.Wasm.Wax.Full.Fragment.LowerCheckTests

open Silmaril.Wasm.Wax.Full.Fragment

-- tests/wax/valid/add.wax
def src_add : String := r###"#[export = "add"]
fn add(x: i32, y: i32) -> i32 {
    x + y;
}
"###
#guard checkSourceLower src_add

-- tests/wax/valid/empty_blocktype.wax
def src_empty_blocktype : String := r###"// `()` as a block type is the omitted block type (parser.mly `blocktype`).
fn f() -> i32 {
  do () { 1 }
}
fn g(c: i32) -> i32 {
  let x = if c => () { 2; } else { 3; };
  let y = loop () { 4; };
  x + y;
}
"###
#guard checkSourceLower src_empty_blocktype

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
#guard checkSourceLower src_imports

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
#guard checkSourceLower src_module_fields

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
#guard checkSourceLower src_multivalue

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
#guard checkSourceLower src_numeric

/-- Regression: upstream `if-result-inference.t/both-diverge.wax`, fixed in #7730. -/
def src_bothDiverge : String := "fn f(c: i32) -> i32 {\n    if c { return 1; } else { return 2; }\n}\n"
#guard checkSourceLower src_bothDiverge

end Silmaril.Wasm.Wax.Full.Fragment.LowerCheckTests
