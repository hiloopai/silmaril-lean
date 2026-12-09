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

/-! # Full pipeline golden: Wax source to WAT and to Wasm

`tests/wax-full/text/pipeline.wax` goes through the whole Lean pipeline:
`parseString` (#7751), then `Lower.lowerModule` (#7730), then this track's
`Wat.renderModule` and `Resolve.module_` with `Binary.outputBytes`. The results are
compared, byte for byte, with the reference compiler `wax` v0.3.0, run with
`-X custom-descriptors`:
- `wax-mode` with `-f wat --unfold`;
- `plain` with `-f wat --unfold --desugar`;
- the bytes with `--validate`.

The source and the expected outputs are embedded below (`pipeline…` definitions), so a
change to any of them rebuilds this module; `tests/wax-full/text/modules.py` checks that
`pipelineSource` is the fixture file and that the expectations are the reference
compiler's outputs.

This is a golden test on one program, inside the lanes #7730 covers today (types, aliases,
imports, globals, functions with numeric, locals and control lanes and direct calls, start,
exports, module name, features). It is not a proof of compiler correctness.
-/

namespace Silmaril.Wasm.Wax.Full.Wat.PipelineTests

meta section

open Target

def pipelineSource : String := r#"#![module = "demo"]
#![feature = "custom-descriptors"]
type word = i64;
import "env" { fn log(x: i32); }
const base: i32 = 40;
let counter = 0;
#[export]
fn add(x: i32, y: i32) -> i32 { x + y; }
#[export = "main"]
#[start]
fn run() { counter = add(base, 2); log(counter); }
fn wide(w: word) -> word { w * 2; }
fn count(n: i32) -> i32 {
  let total = 0;
  let i = 0;
  while i <s n { total = total + i; i = i + 1; }
  if total >s 100 { return 100; }
  total;
}
"#

def pipelineWax : String := r#"(module $demo
  (@feature "custom-descriptors")
  (@type $word i64)
  (import "env" "log" (func $log (param $x i32)))
  (global $base i32
    i32.const 40
  )
  (global $counter (mut i32)
    i32.const 0
  )
  (func $add (export "add") (param $x i32) (param $y i32) (result i32)
    local.get $x
    local.get $y
    i32.add
  )
  (func $run (export "main")
    global.get $base
    i32.const 2
    call $add
    global.set $counter
    global.get $counter
    call $log
  )
  (start $run)
  (func $wide (param $w (@type $word)) (result (@type $word))
    local.get $w
    i64.const 2
    i64.mul
  )
  (func $count (param $n i32) (result i32)
    (local $total i32) (local $i i32)
    i32.const 0
    local.set $total
    i32.const 0
    local.set $i
    loop $loop
      local.get $i
      local.get $n
      i32.lt_s
      if
        local.get $total
        local.get $i
        i32.add
        local.set $total
        local.get $i
        i32.const 1
        i32.add
        local.set $i
        br $loop
      end
    end
    local.get $total
    i32.const 100
    i32.gt_s
    if
      i32.const 100
      return
    end
    local.get $total
  )
)
"#

def pipelinePlain : String := r#"(module $demo
  (import "env" "log" (func $log (param $x i32)))
  (global $base i32
    i32.const 40
  )
  (global $counter (mut i32)
    i32.const 0
  )
  (func $add (export "add") (param $x i32) (param $y i32) (result i32)
    local.get $x
    local.get $y
    i32.add
  )
  (func $run (export "main")
    global.get $base
    i32.const 2
    call $add
    global.set $counter
    global.get $counter
    call $log
  )
  (start $run)
  (func $wide (param $w i64) (result i64)
    local.get $w
    i64.const 2
    i64.mul
  )
  (func $count (param $n i32) (result i32)
    (local $total i32) (local $i i32)
    i32.const 0
    local.set $total
    i32.const 0
    local.set $i
    loop $loop
      local.get $i
      local.get $n
      i32.lt_s
      if
        local.get $total
        local.get $i
        i32.add
        local.set $total
        local.get $i
        i32.const 1
        i32.add
        local.set $i
        br $loop
      end
    end
    local.get $total
    i32.const 100
    i32.gt_s
    if
      i32.const 100
      return
    end
    local.get $total
  )
)
"#

def pipelineHex : String := r#"0061736d0100000001180560017f0060027f7f017f60000060017e017e60017f017f020b0103656e76036c6f67000003050401020304060b027f0041280b7f0141000b070e02036164640001046d61696e00020801020a57040700200020016a0b0e002300410210012401230110000b0700200042027e0b3601027f4100210141002102034020022000480440200120026a2101200241016a21020c010b0b200141e4004a044041e4000f0b20010b00250f7461726765745f6665617475726573012b12637573746f6d2d64657363726970746f72730067046e616d6500050464656d6f011d0500036c6f670103616464020372756e0304776964650405636f756e74021d0301020001780101790301000177040300016e0105746f74616c020169030901040100046c6f6f700710020004626173650107636f756e746572"#


def lowered : Except String Target.Text.Module := do
  let m ← match parseString pipelineSource with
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

#guard wat .wax == pipelineWax
#guard wat .plain == pipelinePlain
#guard wasm == pipelineHex

end

end Silmaril.Wasm.Wax.Full.Wat.PipelineTests
