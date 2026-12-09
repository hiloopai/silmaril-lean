module

import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Parse.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs

/-! # Layout golden: field and header breaking on a production-lowered program

`tests/wax-full/text/layout.wax` goes through production parsing and lowering
(`parseString`, `Lower.lowerModule`), then `Wat.renderModule` in both modes, and through
`Resolve.module_` with `Binary.outputBytes`. The results equal `wax` v0.3.0's
`-f wat --unfold`, `--unfold --desugar` and binary output byte for byte.

The program exercises the module-field layouts that upstream breaks at its 78-column
margin. In a scoped pass over the conformance corpus, these were the largest group of
text-only differences: 89 of the 129 mismatching renderings were layout only.
- **A long function head.** The signature goes on the next line, filled; `(local …)`
  declarations pack into lines.
- **A long import or type definition.** The description, or the `(sub …)` list, goes on
  the next line, and the closing parenthesis stands alone.
- **A long element segment.** The items are filled on the next line.
- **A hinted instruction that does not fit after its annotation.** It starts a line of its
  own.

Source and expectations are embedded, so a change to either rebuilds this module.
`tests/wax-full/text/modules.py` (item 12) checks them against the fixture file and the
reference compiler.
-/

namespace Silmaril.Wasm.Wax.Full.Wat.LayoutTests

meta section

open Target

def layoutSource : String := r#"#![module = "layout"]
type shape = open { kind: i32 };
type colored_square: shape = { kind: i32, side: f64, rgb: i32 };
type box = { v: i32 };
type thunk = fn() -> i32;
import "wasi_snapshot_preview1" { fn proc_exit(code: i32); }
table first: &?func [1];
table second: &?func [4, 4];
elem boot: &?func @ second[1] = [one, two];
elem pool: &?func = [one, two, three];
fn one() -> i32 { 1 }
fn two() -> i32 { 2 }
fn three() -> i32 { 3 }
#[export = "a_function_with_a_long_name"]
fn a_function_with_a_long_name(first_argument: i32, second_argument: i64) -> i64 {
    let a: i32; let b: i64; let c: f64; let d: f32; let e: i32; let f: i64; let g: f64;
    a = first_argument; b = second_argument; c = 1.0; d = 2.0; e = a; f = b; g = c;
    second_argument
}
#[export = "unbox"]
fn unbox(r: &?any) -> i32 {
    'none: do {
        'boxed: do &box {
            #[likely] br_on_cast 'boxed &box (#[unlikely] br_on_null 'none r);
            return -1;
        }
        return _.v;
    }
    return 0;
}
#[export = "load"]
fn load(dst: i32) -> i32 {
    second.init(pool, dst, 0, 3);
    pool.drop();
    boot.drop();
    first[0] = three;
    (second[dst] as &?thunk)() + (first[0] as &?thunk)()
}
#[export = "kind"]
fn kind(s: &colored_square) -> i32 { s.kind }
"#

def layoutWax : String := r#"(module $layout
  (type $shape (sub (struct (field $kind i32))))
  (type $colored_square
    (sub final $shape
      (struct (field $kind i32) (field $side f64) (field $rgb i32)))
  )
  (type $box (struct (field $v i32)))
  (type $thunk (func (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit"
    (func $proc_exit (param $code i32))
  )
  (table $first 1 funcref)
  (table $second 4 4 funcref)
  (elem $boot (table $second) (i32.const 1) funcref
    (item ref.func $one) (item ref.func $two)
  )
  (elem $pool funcref
    (item ref.func $one) (item ref.func $two) (item ref.func $three)
  )
  (func $one (result i32)
    i32.const 1
  )
  (func $two (result i32)
    i32.const 2
  )
  (func $three (result i32)
    i32.const 3
  )
  (func $a_function_with_a_long_name (export "a_function_with_a_long_name")
    (param $first_argument i32) (param $second_argument i64) (result i64)
    (local $a i32) (local $b i64) (local $c f64) (local $d f32) (local $e i32)
    (local $f i64) (local $g f64)
    local.get $first_argument
    local.set $a
    local.get $second_argument
    local.set $b
    f64.const 1.0
    local.set $c
    f32.const 2.0
    local.set $d
    local.get $a
    local.set $e
    local.get $b
    local.set $f
    local.get $c
    local.set $g
    local.get $second_argument
  )
  (func $unbox (export "unbox") (param $r anyref) (result i32)
    block $none
      block $boxed (result (ref $box))
        local.get $r
        (@metadata.code.branch_hint "\00") br_on_null $none
        (@metadata.code.branch_hint "\01")
        br_on_cast $boxed (ref any) (ref $box)
        i32.const -1
        return
      end
      struct.get $box $v
      return
    end
    i32.const 0
    return
  )
  (func $load (export "load") (param $dst i32) (result i32)
    local.get $dst
    i32.const 0
    i32.const 3
    table.init $second $pool
    elem.drop $pool
    elem.drop $boot
    i32.const 0
    ref.func $three
    table.set $first
    local.get $dst
    call_indirect $second (type $thunk)
    i32.const 0
    call_indirect $first (type $thunk)
    i32.add
  )
  (func $kind (export "kind") (param $s (ref $colored_square)) (result i32)
    local.get $s
    struct.get $colored_square $kind
  )
)
"#

def layoutPlain : String := r#"(module $layout
  (type $shape (sub (struct (field $kind i32))))
  (type $colored_square
    (sub final $shape
      (struct (field $kind i32) (field $side f64) (field $rgb i32)))
  )
  (type $box (struct (field $v i32)))
  (type $thunk (func (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit"
    (func $proc_exit (param $code i32))
  )
  (table $first 1 funcref)
  (table $second 4 4 funcref)
  (elem $boot (table $second) (i32.const 1) funcref
    (item ref.func $one) (item ref.func $two)
  )
  (elem $pool funcref
    (item ref.func $one) (item ref.func $two) (item ref.func $three)
  )
  (func $one (result i32)
    i32.const 1
  )
  (func $two (result i32)
    i32.const 2
  )
  (func $three (result i32)
    i32.const 3
  )
  (func $a_function_with_a_long_name (export "a_function_with_a_long_name")
    (param $first_argument i32) (param $second_argument i64) (result i64)
    (local $a i32) (local $b i64) (local $c f64) (local $d f32) (local $e i32)
    (local $f i64) (local $g f64)
    local.get $first_argument
    local.set $a
    local.get $second_argument
    local.set $b
    f64.const 1.0
    local.set $c
    f32.const 2.0
    local.set $d
    local.get $a
    local.set $e
    local.get $b
    local.set $f
    local.get $c
    local.set $g
    local.get $second_argument
  )
  (func $unbox (export "unbox") (param $r anyref) (result i32)
    block $none
      block $boxed (result (ref $box))
        local.get $r
        (@metadata.code.branch_hint "\00") br_on_null $none
        (@metadata.code.branch_hint "\01")
        br_on_cast $boxed (ref any) (ref $box)
        i32.const -1
        return
      end
      struct.get $box $v
      return
    end
    i32.const 0
    return
  )
  (func $load (export "load") (param $dst i32) (result i32)
    local.get $dst
    i32.const 0
    i32.const 3
    table.init $second $pool
    elem.drop $pool
    elem.drop $boot
    i32.const 0
    ref.func $three
    table.set $first
    local.get $dst
    call_indirect $second (type $thunk)
    i32.const 0
    call_indirect $first (type $thunk)
    i32.add
  )
  (func $kind (export "kind") (param $s (ref $colored_square)) (result i32)
    local.get $s
    struct.get $colored_square $kind
  )
)
"#

def layoutHex : String := r#"0061736d0100000001340950005f017f004f01005f037f007c007f005f017f006000017f60017f0060027f7e017e60016e017f60017f017f60016401017f02240116776173695f736e617073686f745f70726576696577310970726f635f65786974000403080703030305060708040802700001700104040735041b615f66756e6374696f6e5f776974685f615f6c6f6e675f6e616d65000405756e626f780005046c6f61640006046b696e640007091a02060141010b7002d2010bd2020b057003d2010bd2020bd2030b0023196d657461646174612e636f64652e6272616e63685f68696e740105020801000a01010a950107040041010b040041020b040041030b3807017f017e017c017d017f017e017c200021022001210344000000000000f03f21044300000040210520022106200321072004210820010b1e0002400264022000d501fb1800006e02417f0f0bfb0202000f0b41000f0b2300200041004103fc0c0101fc0d01fc0d004100d2032600200011030141001103006a0b08002000fb0201000b00a502046e616d650007066c61796f7574014d08000970726f635f6578697401036f6e65020374776f03057468726565041b615f66756e6374696f6e5f776974685f615f6c6f6e675f6e616d650505756e626f7806046c6f616407046b696e64024a040409000e66697273745f617267756d656e74010f7365636f6e645f617267756d656e740201610301620401630501640601650701660801670501000172060100036473740701000173031001050200046e6f6e650105626f78656404240400057368617065010e636f6c6f7265645f7371756172650203626f7803057468756e6b0510020005666972737401067365636f6e64080d020004626f6f740104706f6f6c0a2103000100046b696e64010300046b696e6401047369646502037267620201000176"#

def lowered : Except String Target.Text.Module := do
  let m ← match parseString layoutSource with
    | .ok m => pure m
    | .error e => throw s!"parse error: {e.message}"
  Lower.lowerModule m

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

def wat (mode : Mode) : String :=
  match lowered >>= renderModule mode with
  | .ok s => s
  | .error e => "error: " ++ e

def wasm : String :=
  match lowered >>= Resolve.module_ {} >>= Binary.outputBytes with
  | .ok b => hex b.toList
  | .error e => "error: " ++ e

#guard wat .wax == layoutWax
#guard wat .plain == layoutPlain
#guard wasm == layoutHex

end

end Silmaril.Wasm.Wax.Full.Wat.LayoutTests
