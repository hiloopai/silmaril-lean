module

import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs

/-! # Statement-level conditionals: rendering and refusal on constructed target IR

**These tests construct the target IR by hand.** They do not exercise production lowering
of statement-level `#[if]`, which is still reported as unsupported by the lowering lane
(#8069). For each configuration of `tests/wax-full/text/cond/{guarded-call,nested-guard}.wax`,
the `Text.Module` below is the one the reference compiler's output corresponds to:
- an unresolved guard is `Instr.ifAnnotation`;
- a resolved guard is the chosen branch's instructions, inlined.

The checks are:
- wax mode prints exactly `wax -f wat --unfold` with the same `-D` definitions (comment
  and blank lines dropped);
- where every guard is resolved, plain mode prints exactly `--unfold --desugar`, and
  `Resolve.module_` with `Binary.outputBytes` gives the reference binary;
- where a guard is unresolved, plain mode and the resolver refuse, as the reference's
  `--desugar` and binary output do.

The configurations are:
- `guarded-call`: none, and `-D trace`;
- `nested-guard`: none; `-D a` and `-D b` (partially specialized: one guard stays);
  `-D a=false`; `-D a -D b=false`.

`tests/wax-full/text/modules.py` (item 11) checks every expectation below against `wax`
v0.3.0. The plain and binary expectations here are the reference's outputs and this
file's constructed IR; they say nothing about production lowering. With
`WAX_CANDIDATE=EXE`, the script separately compares a candidate compiler on the same
configurations in three modes:
- Wax WAT;
- plain WAT, or its refusal where a guard stays open;
- binary, or its refusal where a guard stays open.

`WAX_CANDIDATE_STRICT=1` enforces the Wax-WAT verdicts only; `WAX_CANDIDATE_STRICT=all`
enforces all three. A refusal counts only with the mode's own diagnostic, the reference's
`cannot be desugared to plain WebAssembly text` or `cannot be emitted to the WebAssembly
binary format`. A crash, a missing output file, or any other failure fails a strict run.
Setting the strict flag without a candidate, or to a value other than `1` or `all`
(including the empty string), is an error. The production lowering of
statement guards on main is #8075. -/

namespace Silmaril.Wasm.Wax.Full.Wat.CondTests

meta section

open Target Target.Text

def callNoneWax : String := r#"(func $log (param $x i32) (result i32)
  local.get $x
)
(func $f (export "f") (param $x i32) (result i32)
  (local $y i32)
  local.get $x
  local.set $y
  (@if $trace (@then local.get $y call $log local.set $y))
  local.get $y
)
"#

def callTraceWax : String := r#"(func $log (param $x i32) (result i32)
  local.get $x
)
(func $f (export "f") (param $x i32) (result i32)
  (local $y i32)
  local.get $x
  local.set $y
  local.get $y
  call $log
  local.set $y
  local.get $y
)
"#

def nestNoneWax : String := r#"(func $f (export "f") (param $x i32) (result i32)
  (local $y i32)
  local.get $x
  local.set $y
  (@if $a
    (@then
      local.get $y
      i32.const 1
      i32.add
      local.set $y
      (@if $b
        (@then local.get $y i32.const 2 i32.mul local.set $y)
        (@else local.get $y i32.const 2 i32.sub local.set $y)))
    (@else i32.const 0 local.set $y))
  local.get $y
)
"#

def nestAWax : String := r#"(func $f (export "f") (param $x i32) (result i32)
  (local $y i32)
  local.get $x
  local.set $y
  local.get $y
  i32.const 1
  i32.add
  local.set $y
  (@if $b
    (@then local.get $y i32.const 2 i32.mul local.set $y)
    (@else local.get $y i32.const 2 i32.sub local.set $y))
  local.get $y
)
"#

def nestBWax : String := r#"(func $f (export "f") (param $x i32) (result i32)
  (local $y i32)
  local.get $x
  local.set $y
  (@if $a
    (@then
      local.get $y
      i32.const 1
      i32.add
      local.set $y
      local.get $y
      i32.const 2
      i32.mul
      local.set $y)
    (@else i32.const 0 local.set $y))
  local.get $y
)
"#

def nestNotAWax : String := r#"(func $f (export "f") (param $x i32) (result i32)
  (local $y i32)
  local.get $x
  local.set $y
  i32.const 0
  local.set $y
  local.get $y
)
"#

def nestANotBWax : String := r#"(func $f (export "f") (param $x i32) (result i32)
  (local $y i32)
  local.get $x
  local.set $y
  local.get $y
  i32.const 1
  i32.add
  local.set $y
  local.get $y
  i32.const 2
  i32.sub
  local.set $y
  local.get $y
)
"#

def callTracePlain : String := r#"(func $log (param $x i32) (result i32)
  local.get $x
)
(func $f (export "f") (param $x i32) (result i32)
  (local $y i32)
  local.get $x
  local.set $y
  local.get $y
  call $log
  local.set $y
  local.get $y
)
"#

def callTraceHex : String := r#"0061736d0100000001060160017f017f0303020000070501016600010a1702040020000b1001017f2000210120011000210120010b0020046e616d6501090200036c6f67010166020e0200010001780102000178010179"#

def nestNotAPlain : String := r#"(func $f (export "f") (param $x i32) (result i32)
  (local $y i32)
  local.get $x
  local.set $y
  i32.const 0
  local.set $y
  local.get $y
)
"#

def nestNotAHex : String := r#"0061736d0100000001060160017f017f03020100070501016600000a10010e01017f200021014100210120010b0016046e616d650104010001660209010002000178010179"#

def nestANotBPlain : String := r#"(func $f (export "f") (param $x i32) (result i32)
  (local $y i32)
  local.get $x
  local.set $y
  local.get $y
  i32.const 1
  i32.add
  local.set $y
  local.get $y
  i32.const 2
  i32.sub
  local.set $y
  local.get $y
)
"#

def nestANotBHex : String := r#"0061736d0100000001060160017f017f03020100070501016600000a1a011801017f20002101200141016a2101200141026b210120010b0016046e616d650104010001660209010002000178010179"#

def thenOnlyWax : String := r#"(@if $a
  (@then (func $g (result i32) i32.const 1))
)
(@if $b
  (@then (global $k i32 i32.const 2))
)
(func $h (export "h") (result i32)
  i32.const 3
)
(@if (not $a) (@then (export "alias" (func $h))))
"#

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

def renderM (mode : Mode) (m : Target.Text.Module) : String :=
  match renderModule mode m with
  | .ok s => s
  | .error e => "error: " ++ e

def bytesM (m : Target.Text.Module) : String :=
  match Resolve.module_ {} m >>= Binary.outputBytes with
  | .ok b => hex b.toList
  | .error e => "error: " ++ e

def v (s : String) : TIdx := .id s
def lg (x : String) : TInstr := .localGet (v x)
def ls (x : String) : TInstr := .localSet (v x)
def i32c (l : String) : TInstr := .const (.i32 l)
def op (o : IntBinOp) : TInstr := .binOp (.i32 o)
def sig (ps : List (String × TValType)) (rs : List TValType) : TFuncType :=
  ⟨(ps.map fun (n, t) => (some n, t)).toArray, rs.toArray⟩

def fnF (body : List TInstr) : ModuleField :=
  .func (some "f") (none, some (sig [("x", .i32)] [.i32])) [(some "y", .i32)]
    ([lg "x", ls "y"] ++ body ++ [lg "y"]) ["f"] none

/-! ## `guarded-call.wax`: `#[if(trace)] { y = log(y); }` -/

def logFn : ModuleField :=
  .func (some "log") (none, some (sig [("x", .i32)] [.i32])) [] [lg "x"] [] none
def callBody : List TInstr := [lg "y", .call (v "log"), ls "y"]

def callNone : Target.Text.Module := { fields := [logFn, fnF [.ifAnnotation (.var "trace") callBody none]] }
def callTrace : Target.Text.Module := { fields := [logFn, fnF callBody] }

#guard renderM .wax callNone == callNoneWax
#guard renderM .plain callNone == "error: (@if …) has no plain WAT form; specialize it first"
#guard bytesM callNone == "error: conditional annotations cannot be emitted to the binary format"
#guard renderM .wax callTrace == callTraceWax
#guard renderM .plain callTrace == callTracePlain
#guard bytesM callTrace == callTraceHex

/-! ## `nested-guard.wax`: `#[if(a)] { …; #[if(b)] { … } #[else] { … } } #[else] { … }` -/

def incr : List TInstr := [lg "y", i32c "1", op .add, ls "y"]
def dbl : List TInstr := [lg "y", i32c "2", op .mul, ls "y"]
def sub2 : List TInstr := [lg "y", i32c "2", op .sub, ls "y"]
def zero : List TInstr := [i32c "0", ls "y"]
def inner : TInstr := .ifAnnotation (.var "b") dbl (some sub2)

def nestNone : Target.Text.Module :=
  { fields := [fnF [.ifAnnotation (.var "a") (incr ++ [inner]) (some zero)]] }
/-- `-D a`: the outer guard is resolved and the inner one stays. -/
def nestA : Target.Text.Module := { fields := [fnF (incr ++ [inner])] }
/-- `-D b`: the inner guard is resolved inside the unresolved outer one. -/
def nestB : Target.Text.Module :=
  { fields := [fnF [.ifAnnotation (.var "a") (incr ++ dbl) (some zero)]] }
def nestNotA : Target.Text.Module := { fields := [fnF zero] }
def nestANotB : Target.Text.Module := { fields := [fnF (incr ++ sub2)] }

#guard renderM .wax nestNone == nestNoneWax
#guard renderM .wax nestA == nestAWax
#guard renderM .wax nestB == nestBWax
#guard renderM .wax nestNotA == nestNotAWax
#guard renderM .wax nestANotB == nestANotBWax
#guard [nestNone, nestA, nestB].all fun m =>
  renderM .plain m == "error: (@if …) has no plain WAT form; specialize it first" &&
  bytesM m == "error: conditional annotations cannot be emitted to the binary format"
#guard renderM .plain nestNotA == nestNotAPlain
#guard renderM .plain nestANotB == nestANotBPlain
#guard bytesM nestNotA == nestNotAHex
#guard bytesM nestANotB == nestANotBHex

/-! ## `then-only.wax`: module-level guards without `#[else]`

Upstream breaks a top-level `(@if …)` whose branch holds a function body or an initializer
(instructions printed one per line), however short; a guarded export stays on one line. -/

def thenOnly : Target.Text.Module where
  fields := [
    .moduleIf (.var "a") [.func (some "g") (none, some (sig [] [.i32])) [] [i32c "1"] [] none] none,
    .moduleIf (.var "b") [.global (some "k") ⟨false, .i32⟩ [i32c "2"] []] none,
    .func (some "h") (none, some (sig [] [.i32])) [] [i32c "3"] ["h"] none,
    .moduleIf (.not (.var "a")) [.«export» "alias" .func (v "h")] none]

#guard renderM .wax thenOnly == thenOnlyWax

end

end Silmaril.Wasm.Wax.Full.Wat.CondTests
