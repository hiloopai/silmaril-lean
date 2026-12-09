module

import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Wat.Tests
import Silmaril.Wasm.Wax.Full.Compile.Wat.Image.Defs
import Silmaril.Wasm.Wax.Full.Compile.Wat.Plain.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Wat.Plain.Defs
import Silmaril.Wasm.Wax.Full.Compile.Text.Hints.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Wat.Image.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Hints.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs

namespace Silmaril.Wasm.Wax.Full.Wat.ModuleTests

meta section

open Target Target.Text Silmaril.Wasm.Wax.Full.Escape Silmaril.Wasm.Wax.Full.Resolve
open Silmaril.Wasm.Wax.Full.Wat.Tests

def renderM (mode : Mode) (m : Target.Text.Module) : String :=
  match renderModule mode m with
  | .ok s => s
  | .error e => "error: " ++ e

def bytesM (opts : Options) (m : Target.Text.Module) : String :=
  match module_ opts m with
  | .error e => "error: " ++ e
  | .ok o => match Binary.outputBytes o with
    | .ok b => hex b.toList
    | .error e => "error: " ++ e

def fn (id : String) (tu : TTypeUse) (body : List TInstr)
    (locals : List (Option String × TValType) := []) (ex : List String := [])
    (prio : Option Priority := none) : ModuleField :=
  .func (some id) tu locals body ex prio

def named (ps : List (String × TValType)) (rs : List TValType) : TFuncType :=
  ⟨(ps.map fun (n, t) => (some n, t)).toArray, rs.toArray⟩

def sub1 (name : String) (c : CompType TIdx String) : Target.RecType TIdx String :=
  #[(some name, { typ := c, supertype := none, final := true })]

/-! ## Expected outputs

`golden.py --modules` reads these definitions from this file: it checks the `…Wax` and
`…Plain` renderings against the reference compiler's (`--unfold`, and `--unfold
--desugar`, with comments and blank lines dropped), checks that the `…Hex` bytes are the
reference compiler's binary, and reads the `…Plain` renderings back with `wasm-tools
parse`. -/

def textWax : String := r#"(@feature "custom-descriptors")
(type $ft (func (param i32) (result i32)))
(type $bt (func (param i32 i64) (result i64)))
(type $st (struct (field $x (mut i32)) (field $"y z" i64)))
(@type $int i32)
(memory $m 1)
(memory $"mem two" i64 1 2)
(table $t 4 funcref)
(table $t2 2 funcref)
(global $g (mut i32)
  i32.const 0
)
(tag $e (param i32))
(data $d "\00\01\74\65\78\74\ff")
(data $"utf8 ok" "héllo\n\"q\"\\")
(elem $el func $callee)
(func $callee (type $ft)
  local.get 0
)
(func $blocks (param $"a b" i32) (param $q i64) (result i64)
  (local $tmp (@type $int))
  local.get $"a b"
  local.get $q
  block (type $bt)
    drop
    drop
    i64.const 5
  end
  local.get 0
  block (param i64 i32) (result i64)
    drop
  end
  loop $l (result i32)
    i32.const 1
    br_if $l
    i32.const 2
  end
  local.set $tmp
  local.get $tmp
  i32.const 0
  call_indirect $t2 (type $ft)
  i32.const 1
  call_indirect (param i32) (result i32)
  drop
)
(func $hinted (param $p i32) (result i32)
  local.get $p
  (@metadata.code.instr_freq (freq 4)) call $callee
  (@metadata.code.instr_freq "\10") call $callee
  (@metadata.code.instr_freq (never_opt)) call $callee
  (@metadata.code.instr_freq (always_opt))
  block
    nop
  end
  drop
  local.get $p
  i32.const 0
  (@metadata.code.call_targets (target $callee 0.73) (target 0 0.05))
  call_indirect (type $ft)
  drop
  block $b
    local.get $p
    (@metadata.code.branch_hint "\00") br_if $b
  end
  local.get $p
  (@metadata.code.branch_hint "\01")
  if (result i32)
    i32.const 1
  else
    i32.const 2
  end
)
(func $operands (param $p i32)
  i64.const 0
  local.get $p
  i32.store $"mem two" offset=8 align=2
  local.get $p
  i32.load
  drop
  local.get $p
  i64.load8_u offset=1
  drop
  i32.const 0
  i32.const 0
  i32.const 1
  memory.init $m $d
  i32.const 0
  i64.const 0
  i32.const 1
  memory.copy $m $"mem two"
  data.drop $"utf8 ok"
  i32.const 0
  i32.const 0
  i32.const 1
  table.init $t2 $el
  i32.const 0
  i32.const 0
  i32.const 0
  table.copy
  elem.drop $el
  table.size $t
  drop
  struct.new_default $st
  struct.get $st $"y z"
  drop
  i32.const 0x10
  global.set $g
  f64.const -0x1.8p+1
  drop
  f32.const nan:0x200000
  drop
  v128.const f32x4 1.5 -0 inf 0x1p-149
  drop
  i32.const -1
  throw $e
)
(func $wrap (param $p i32)
  block $a0
    block $a1
      block $a2
        block $a3
          local.get $p
          br_table $a0 $a1 $a2 $a3 $a0 $a1 $a2 $a3 $a0 $a1 $a2 $a3 $a0 $a1 $a2
          $a3 $a0
        end
      end
    end
  end
  local.get $p
  i32.const 0
  (@metadata.code.call_targets
    (target $callee 0.25)
    (target $blocks 0.25)
    (target $hinted 0.25)
    (target $operands 0.25)) call_indirect (type $ft)
  drop
)
"#

def textPlain : String := r#"(type $ft (func (param i32) (result i32)))
(type $bt (func (param i32 i64) (result i64)))
(type $st (struct (field $x (mut i32)) (field $"y z" i64)))
(memory $m 1)
(memory $"mem two" i64 1 2)
(table $t 4 funcref)
(table $t2 2 funcref)
(global $g (mut i32)
  i32.const 0
)
(tag $e (param i32))
(data $d "\00\01\74\65\78\74\ff")
(data $"utf8 ok" "héllo\n\"q\"\\")
(elem $el func $callee)
(func $callee (type $ft)
  local.get 0
)
(func $blocks (param $"a b" i32) (param $q i64) (result i64)
  (local $tmp i32)
  local.get $"a b"
  local.get $q
  block (type $bt)
    drop
    drop
    i64.const 5
  end
  local.get 0
  block (param i64 i32) (result i64)
    drop
  end
  loop $l (result i32)
    i32.const 1
    br_if $l
    i32.const 2
  end
  local.set $tmp
  local.get $tmp
  i32.const 0
  call_indirect $t2 (type $ft)
  i32.const 1
  call_indirect (param i32) (result i32)
  drop
)
(func $hinted (param $p i32) (result i32)
  local.get $p
  (@metadata.code.instr_freq (freq 4)) call $callee
  (@metadata.code.instr_freq "\10") call $callee
  (@metadata.code.instr_freq (never_opt)) call $callee
  (@metadata.code.instr_freq (always_opt))
  block
    nop
  end
  drop
  local.get $p
  i32.const 0
  (@metadata.code.call_targets (target $callee 0.73) (target 0 0.05))
  call_indirect (type $ft)
  drop
  block $b
    local.get $p
    (@metadata.code.branch_hint "\00") br_if $b
  end
  local.get $p
  (@metadata.code.branch_hint "\01")
  if (result i32)
    i32.const 1
  else
    i32.const 2
  end
)
(func $operands (param $p i32)
  i64.const 0
  local.get $p
  i32.store $"mem two" offset=8 align=2
  local.get $p
  i32.load
  drop
  local.get $p
  i64.load8_u offset=1
  drop
  i32.const 0
  i32.const 0
  i32.const 1
  memory.init $m $d
  i32.const 0
  i64.const 0
  i32.const 1
  memory.copy $m $"mem two"
  data.drop $"utf8 ok"
  i32.const 0
  i32.const 0
  i32.const 1
  table.init $t2 $el
  i32.const 0
  i32.const 0
  i32.const 0
  table.copy
  elem.drop $el
  table.size $t
  drop
  struct.new_default $st
  struct.get $st $"y z"
  drop
  i32.const 0x10
  global.set $g
  f64.const -0x1.8p+1
  drop
  f32.const nan:0x200000
  drop
  v128.const f32x4 1.5 -0 inf 0x1p-149
  drop
  i32.const -1
  throw $e
)
(func $wrap (param $p i32)
  block $a0
    block $a1
      block $a2
        block $a3
          local.get $p
          br_table $a0 $a1 $a2 $a3 $a0 $a1 $a2 $a3 $a0 $a1 $a2 $a3 $a0 $a1 $a2
          $a3 $a0
        end
      end
    end
  end
  local.get $p
  i32.const 0
  (@metadata.code.call_targets
    (target $callee 0.25)
    (target $blocks 0.25)
    (target $hinted 0.25)
    (target $operands 0.25)) call_indirect (type $ft)
  drop
)
"#

def textHex : String := r#"0061736d01000000011c0560017f017f60027f7e017e5f027f017e0060017f0060027e7f017e030605000100030304070270000470000205060200010501020d030100030606017f0141000b090501010001000c01020023196d657461646174612e636f64652e6272616e63685f68696e740102021a01001f01010028186d657461646174612e636f64652e696e7374725f6672657101020403012205011007010009017f00301a6d657461646174612e636f64652e63616c6c5f746172676574730202011204004900050401260800190119021903190a850205040020000b2d01017f2000200102011a1a42050b200002041a0b037f41010d0041020b21022002410011000141011100001a0b280020001000100010000240010b1a200041001100001a024020000d000b2000047f41010541020b0b7b00420020003641010820002802001a20003100011a410041004101fc080000410042004101fc0a0001fc0901410041004101fc0c0001410041004100fc0e0000fc0d00fc10001afb0102fb0202011a411024004400000000000008c01a430000a07f1afd0c0000c03f000000800000807f010000001a417f08000b2b00024002400240024020000e1003020100030201000302010003020100030b0b0b0b200041001100001a0b0b17020107000174657874ff010b68c3a96c6c6f0a2271225c00250f7461726765745f6665617475726573012b12637573746f6d2d64657363726970746f727300c701046e616d65012905000663616c6c65650106626c6f636b73020668696e74656403086f706572616e6473040477726170021f04010300036120620101710203746d70020100017003010001700401000170031d03010102016c0201010162040400026130010261310202613203026133040d0300026674010262740202737405080200017401027432060d0200016d01076d656d2074776f0704010001670805010002656c090d02000164010775746638206f6b0a0b010202000178010379207a0b0401000165"#

def moduleWax : String := r#"(module $m
  (rec
    (type $ft (func (param i32) (result i32)))
    (type $node
      (sub (struct (field $val i32) (field $next (ref null $node)))))
  )
  (type $v (func))
  (import "env" "g" (func $g (exact (type $ft))))
  (import "env" (item "a" (global $a i32)) (item "b" (global $b i32)))
  (import "lib" (item "x" (func $x (type $v))) (item "y" (memory $ym 1)))
  (import "tags" "e" (tag $e (param i32)))
  (memory $mem (export "mem") 1 4 shared)
  (memory $small 4096 (pagesize 1))
  (table $t 2 funcref)
  (table $tr 1 (ref null $ft)
    ref.null $ft
  )
  (tag $t2 (param i64))
  (global $gl (mut i32)
    i32.const 64
  )
  (export "f" (func $f))
  (export "t2" (tag $t2))
  (start $init)
  (elem (i32.const 0) func $f $g)
  (elem $p funcref (item ref.func $f) (item ref.null func))
  (elem declare func $init)
  (elem (table $tr) (i32.const 0) (ref null $ft) (item ref.func $f))
  (data $d0 (memory $mem) (i32.const 8) "hi")
  (data $d1 "\00\01")
  (data (memory $small) (i32.const 0) "z")
  (func $f (type $ft) (param $n i32) (result i32)
    (@metadata.code.compilation_priority (priority 3) (run_once))
    (local $acc i32) (local $tmp i32) (local $w i64)
    block $out
      loop $again
        local.get $n
        i32.eqz
        (@metadata.code.branch_hint "\00") br_if $out
        local.get $acc
        local.get $n
        i32.add
        local.set $acc
        local.get $n
        i32.const 1
        i32.sub
        local.set $n
        br $again
      end
    end
    i32.const 0
    (@metadata.code.instr_freq (freq 8)) call $g
    drop
    local.get $acc
    i32.const 0
    table.get $tr
    (@metadata.code.call_targets (target $f 0.75)) call_ref $ft
  )
  (func $init
    global.get $a
    global.get $b
    i32.add
    global.set $gl
    call $x
    i32.const 0
    i32.const 0
    i32.const 2
    memory.init $mem $d1
    data.drop $d1
    elem.drop $p
  )
)
"#

def modulePlain : String := r#"(module $m
  (rec
    (type $ft (func (param i32) (result i32)))
    (type $node
      (sub (struct (field $val i32) (field $next (ref null $node)))))
  )
  (type $v (func))
  (import "env" "g" (func $g (exact (type $ft))))
  (import "env" (item "a" (global $a i32)) (item "b" (global $b i32)))
  (import "lib" (item "x" (func $x (type $v))) (item "y" (memory $ym 1)))
  (import "tags" "e" (tag $e (param i32)))
  (memory $mem (export "mem") 1 4 shared)
  (memory $small 4096 (pagesize 1))
  (table $t 2 funcref)
  (table $tr 1 (ref null $ft)
    ref.null $ft
  )
  (tag $t2 (param i64))
  (global $gl (mut i32)
    i32.const 64
  )
  (export "f" (func $f))
  (export "t2" (tag $t2))
  (start $init)
  (elem (i32.const 0) func $f $g)
  (elem $p funcref (item ref.func $f) (item ref.null func))
  (elem declare func $init)
  (elem (table $tr) (i32.const 0) (ref null $ft) (item ref.func $f))
  (data $d0 (memory $mem) (i32.const 8) "hi")
  (data $d1 "\00\01")
  (data (memory $small) (i32.const 0) "z")
  (func $f (type $ft) (param $n i32) (result i32)
    (@metadata.code.compilation_priority (priority 3) (run_once))
    (local $acc i32) (local $tmp i32) (local $w i64)
    block $out
      loop $again
        local.get $n
        i32.eqz
        (@metadata.code.branch_hint "\00") br_if $out
        local.get $acc
        local.get $n
        i32.add
        local.set $acc
        local.get $n
        i32.const 1
        i32.sub
        local.set $n
        br $again
      end
    end
    i32.const 0
    (@metadata.code.instr_freq (freq 8)) call $g
    drop
    local.get $acc
    i32.const 0
    table.get $tr
    (@metadata.code.call_targets (target $f 0.75)) call_ref $ft
  )
  (func $init
    global.get $a
    global.get $b
    i32.add
    global.set $gl
    call $x
    i32.const 0
    i32.const 0
    i32.const 2
    memory.init $mem $d1
    data.drop $d1
    elem.drop $p
  )
)
"#

def moduleHex : String := r#"0061736d01000000011c044e0260017f017f50005f027f0063010060000060017f0060017e0002310403656e760167200003656e76007e037f000201610162036c6962007f02017800020179020001047461677301650400030303020002040d02700002400063000001d0000b050802030104088020000d030100040607017f0141c0000b071003036d656d02010166000202743204010801030920040041000b020200057002d2020bd0700b03000103060141000b630001d2020b0c01030020196d657461646174612e636f64652e6272616e63685f68696e740102010c0100001f186d657461646174612e636f64652e696e7374725f6672657101020122012300221a6d657461646174612e636f64652e63616c6c5f746172676574730102012b02024b002a226d657461646174612e636f64652e636f6d70696c6174696f6e5f7072696f726974790102010002037f0a4c022e02027f017e024003402000450d01200120006a2101200041016b21000c000b0b410010001a20014100250114000b1b00230023016a24021001410041004102fc080101fc0901fc0d010b0b1403020141080b02686901020001020241000b017a00a601046e616d650002016d0110040001670101780201660304696e6974021301020400016e01036163630203746d70030177030f01020200036f75740105616761696e040e030002667401046e6f6465020176050802000174010274720611030002796d01036d656d0205736d616c6c070b030001610101620202676c08040101017009090200026430010264310a0e010102000376616c01046e6578740b080200016501027432"#

def familiesWax : String := r#"(rec (type $ft (func (param i32) (result i32))) (type $ct (cont $ft)))
(type $pt (struct (field $x (mut i32)) (field $y i8)))
(type $arr (array (mut i64)))
(rec
  (type $obj (descriptor $vt) (struct (field i32)))
  (type $vt (describes $obj) (struct (field (ref $ft))))
)
(tag $yield (param i32) (result i32))
(tag $exn (param i32))
(memory $m 1 2 shared)
(memory $m64 i64 1)
(table $tb 1 funcref)
(func $id (type $ft)
  local.get 0
)
(func $switching (param $k (ref $ct)) (result i32)
  block $h (result i32 (ref $ct))
    i32.const 7
    local.get $k
    resume $ct (on $yield $h)
    return
  end
  drop
  drop
  ref.func $id
  cont.new $ct
  drop
  i32.const 1
  suspend $yield
)
(func $wide (param i64 i64 i64 i64) (result i64 i64)
  local.get 0
  local.get 1
  local.get 2
  local.get 3
  i64.add128
  local.get 2
  local.get 3
  i64.sub128
  drop
  drop
  local.get 0
  local.get 1
  i64.mul_wide_s
  drop
  drop
  local.get 0
  local.get 1
  i64.mul_wide_u
)
(func $atomics (param $p i32) (result i32)
  local.get $p
  i32.const 1
  i32.atomic.rmw.add $m
  drop
  local.get $p
  i64.const 1
  i64.const 2
  i64.atomic.rmw16.cmpxchg_u $m offset=8
  drop
  local.get $p
  i32.const 3
  i32.atomic.store8 $m
  atomic.fence
  local.get $p
  i32.const 1
  memory.atomic.notify $m
  drop
  local.get $p
  i32.const 0
  i64.const -1
  memory.atomic.wait32 $m
)
(func $descriptors (param $v (ref (exact $vt))) (result (ref null $obj))
  i32.const 1
  local.get $v
  struct.new_desc $obj
  ref.get_desc $obj
  drop
  ref.null none
  local.get $v
  ref.cast_desc_eq (ref null $obj)
)
(func $gc (param $a (ref null $arr)) (param $o anyref) (result i32)
  i32.const 1
  i32.const 2
  struct.new $pt
  struct.get_s $pt $y
  drop
  local.get $a
  i32.const 0
  i64.const -5
  array.set $arr
  i64.const 1
  i64.const 2
  array.new_fixed $arr 2
  drop
  block $l (result (ref i31))
    local.get $o
    br_on_cast $l anyref (ref i31)
    drop
    i32.const 0
    ref.i31
  end
  drop
  local.get $o
  ref.cast (ref i31)
  i31.get_u
)
(func $exceptions (result i32)
  block $c (result i32)
    try_table
      (catch $exn $c)
      i32.const 4
      throw $exn
    end
    unreachable
  end
  try (result i32)
    i32.const 1
  catch $exn
  catch_all
    i32.const 2
  end
  i32.add
)
(func $simd (param $p i32) (result i32)
  v128.const i32x4 1 2 3 4
  i64.const 0
  v128.load $m64 offset=16
  i32x4.add
  f32.const 1.5
  f32x4.splat
  f32.const 2
  f32x4.splat
  f32.const 3
  f32x4.splat
  f32x4.relaxed_madd
  i8x16.shuffle 0 17 2 19 4 21 6 23 8 25 10 27 12 29 14 31
  i8x16.extract_lane_u 3
  v128.const i64x2 0 -1
  i32x4.all_true
  i32.add
)
(func $numeric (param $p i32) (result f64)
  local.get $p
  f64.const -2.5
  i32.trunc_sat_f64_s
  i64.extend_i32_u
  i64.store32 $m offset=4
  i64.const 3
  i64.load16_s $m64 align=1
  f64.convert_i64_s
)
(func $hints (param $p i32) (result i32)
  block $b
    local.get $p
    (@metadata.code.branch_hint "\01") br_if $b
  end
  local.get $p
  (@metadata.code.branch_hint "\00")
  if (result i32)
    i32.const 1
  else
    i32.const 2
  end
)
"#

def familiesPlain : String := r#"(rec (type $ft (func (param i32) (result i32))) (type $ct (cont $ft)))
(type $pt (struct (field $x (mut i32)) (field $y i8)))
(type $arr (array (mut i64)))
(rec
  (type $obj (descriptor $vt) (struct (field i32)))
  (type $vt (describes $obj) (struct (field (ref $ft))))
)
(tag $yield (param i32) (result i32))
(tag $exn (param i32))
(memory $m 1 2 shared)
(memory $m64 i64 1)
(table $tb 1 funcref)
(func $id (type $ft)
  local.get 0
)
(func $switching (param $k (ref $ct)) (result i32)
  block $h (result i32 (ref $ct))
    i32.const 7
    local.get $k
    resume $ct (on $yield $h)
    return
  end
  drop
  drop
  ref.func $id
  cont.new $ct
  drop
  i32.const 1
  suspend $yield
)
(func $wide (param i64 i64 i64 i64) (result i64 i64)
  local.get 0
  local.get 1
  local.get 2
  local.get 3
  i64.add128
  local.get 2
  local.get 3
  i64.sub128
  drop
  drop
  local.get 0
  local.get 1
  i64.mul_wide_s
  drop
  drop
  local.get 0
  local.get 1
  i64.mul_wide_u
)
(func $atomics (param $p i32) (result i32)
  local.get $p
  i32.const 1
  i32.atomic.rmw.add $m
  drop
  local.get $p
  i64.const 1
  i64.const 2
  i64.atomic.rmw16.cmpxchg_u $m offset=8
  drop
  local.get $p
  i32.const 3
  i32.atomic.store8 $m
  atomic.fence
  local.get $p
  i32.const 1
  memory.atomic.notify $m
  drop
  local.get $p
  i32.const 0
  i64.const -1
  memory.atomic.wait32 $m
)
(func $descriptors (param $v (ref (exact $vt))) (result (ref null $obj))
  i32.const 1
  local.get $v
  struct.new_desc $obj
  ref.get_desc $obj
  drop
  ref.null none
  local.get $v
  ref.cast_desc_eq (ref null $obj)
)
(func $gc (param $a (ref null $arr)) (param $o anyref) (result i32)
  i32.const 1
  i32.const 2
  struct.new $pt
  struct.get_s $pt $y
  drop
  local.get $a
  i32.const 0
  i64.const -5
  array.set $arr
  i64.const 1
  i64.const 2
  array.new_fixed $arr 2
  drop
  block $l (result (ref i31))
    local.get $o
    br_on_cast $l anyref (ref i31)
    drop
    i32.const 0
    ref.i31
  end
  drop
  local.get $o
  ref.cast (ref i31)
  i31.get_u
)
(func $exceptions (result i32)
  block $c (result i32)
    try_table
      (catch $exn $c)
      i32.const 4
      throw $exn
    end
    unreachable
  end
  try (result i32)
    i32.const 1
  catch $exn
  catch_all
    i32.const 2
  end
  i32.add
)
(func $simd (param $p i32) (result i32)
  v128.const i32x4 1 2 3 4
  i64.const 0
  v128.load $m64 offset=16
  i32x4.add
  f32.const 1.5
  f32x4.splat
  f32.const 2
  f32x4.splat
  f32.const 3
  f32x4.splat
  f32x4.relaxed_madd
  i8x16.shuffle 0 17 2 19 4 21 6 23 8 25 10 27 12 29 14 31
  i8x16.extract_lane_u 3
  v128.const i64x2 0 -1
  i32x4.all_true
  i32.add
)
(func $numeric (param $p i32) (result f64)
  local.get $p
  f64.const -2.5
  i32.trunc_sat_f64_s
  i64.extend_i32_u
  i64.store32 $m offset=4
  i64.const 3
  i64.load16_s $m64 align=1
  f64.convert_i64_s
)
(func $hints (param $p i32) (result i32)
  block $b
    local.get $p
    (@metadata.code.branch_hint "\01") br_if $b
  end
  local.get $p
  (@metadata.code.branch_hint "\00")
  if (result i32)
    i32.const 1
  else
    i32.const 2
  end
)
(elem declare func $id)
"#

def familiesHex : String := r#"0061736d0100000001580d4e0260017f017f5d005f027f0178005e7e014e024d055f017f004c045f0164000060016401017f60047e7e7e7e027e7e60017f017f6001646205016304600263036e017f6000017f60017f017c6000027f640160017f00030b0a00060708090a0b080c0804040170000105060203010204010d05020008000e090501030001000023196d657461646174612e636f64652e6272616e63685f68696e740109020501010a01000af7020a040020000b1b00020d41072000e301010000000f0b1a1ad200e0011a4101e2000b22002000200120022003fc1320022003fc141a1a20002001fc151a1a20002001fc160b340020004101fe1e02001a200042014202fe4d01081a20004103fe190000fe030020004101fe0002001a20004100427ffe0102000b140041012000fb2004fb22041ad0712000fb24040b390041014102fb0002fb0302011a20004100427bfb0e0342014202fb0803021a02646c2001fb1801006e6c1a4100fb1c0b1a2001fb166cfb1e0b1c00027f1f4001000100410408010b000b067f410107011941020b6a0b6100fd0c010000000200000003000000040000004200fd00440110fdae01430000c03ffd134300000040fd134300004040fd13fd8502fd0d001102130415061708190a1b0c1d0e1ffd1603fd0c0000000000000000fffffffffffffffffda3016a0b1a0020004400000000000004c0fc02ad3e0204420332400100b90b1300024020000d000b2000047f41010541020b0b00e201046e616d6501520a000269640109737769746368696e67020477696465030761746f6d696373040b64657363726970746f727305026763060a657863657074696f6e73070473696d6408076e756d65726963090568696e7473022707010100016b03010001700401000176050200016101016f0701000170080100017009010001700315040101000168050100016c06010001630901000162041b06000266740102637402027074030361727204036f626a050276740505010002746206090200016d01036d36340a090102020001780101790b0d0200057969656c64010365786e"#

def boundaryWax : String := r#"(type $bytes (array (mut i8)))
(@string $greeting "hi")
(@if (and $debug (not $release))
  (@then (func $log (export "log") (result i32) i32.const 1))
  (@else (func $log (export "log") (result i32) i32.const 0))
)
(func $main (export "main") (result i32)
  call $log
)
"#

def specializedWax : String := r#"(type $bytes (array (mut i8)))
(@string $greeting "hi")
(func $log (export "log") (result i32)
  i32.const 1
)
(func $main (export "main") (result i32)
  call $log
)
"#

def desugaredPlain : String := r#"(type $bytes (array (mut i8)))
(global $greeting (ref $bytes)
  i32.const 104
  i32.const 105
  array.new_fixed $bytes 2
)
(func $log (export "log") (result i32)
  i32.const 1
)
(func $main (export "main") (result i32)
  call $log
)
"#

def desugaredHex : String := r#"0061736d010000000108025e78016000017f0303020101060f0164000041e80041e900fb0800020b070e02036c6f670000046d61696e00010a0b02040041010b040010000b002a046e616d65010c0200036c6f6701046d61696e04080100056279746573070b0100086772656574696e67"#

def itemsElseWax : String := r#"(@if $debug
  (@then
    (global $level i32 i32.const 3)
    (func $trace (export "trace") (param $x i32) (result i32)
      local.get $x
      global.get $level
      i32.mul))
  (@else
    (global $level i32 i32.const 0)
    (func $trace (export "trace") (param $x i32) (result i32) local.get $x)
    (func $quiet (export "quiet") (result i32) global.get $level))
)
"#

def exportGuardWax : String := r#"(func $add (export "add") (param $x i32) (param $y i32) (result i32)
  local.get $x
  local.get $y
  i32.add
)
(@if (not $bootstrap) (@then (export "add_alias" (func $add))))
"#

def stmtIfWax : String := r#"(func $f (export "f") (param $x i32) (result i32)
  (local $y i32)
  local.get $x
  local.set $y
  (@if $debug (@then local.get $y i32.const 2 i32.mul local.set $y))
  (@if $fast
    (@then local.get $y i32.const 1 i32.add local.set $y)
    (@else local.get $y i32.const 1 i32.sub local.set $y))
  local.get $y
)
"#

/-! ## `tests/wax-full/text/text.wat` as a whole module -/

def textModule : Target.Text.Module where
  fields := [
    .featureAnnotation "custom-descriptors",
    .types (sub1 "ft" (.func (sig [.i32] [.i32]))),
    .types (sub1 "bt" (.func (sig [.i32, .i64] [.i64]))),
    .types (sub1 "st" (.struct #[(some "x", ⟨true, .value .i32⟩), (some "y z", ⟨false, .value .i64⟩)])),
    .typeAlias "int" .i32,
    .memory (some "m") ⟨1, none, .i32, none, false⟩ none [],
    .memory (some "mem two") ⟨1, some 2, .i64, none, false⟩ none [],
    .table (some "t") ⟨⟨4, none, .i32, none, false⟩, ref true .func⟩ .default [],
    .table (some "t2") ⟨⟨2, none, .i32, none, false⟩, ref true .func⟩ .default [],
    .global (some "g") ⟨true, .i32⟩ [i32c "0"] [],
    .tag (some "e") (none, some (sig [.i32] [])) [],
    .data (some "d") [.str ⟨#[0, 1, 0x74, 0x65, 0x78, 0x74, 0xff]⟩] .passive,
    .data (some "utf8 ok") [.str "héllo\n\"q\"\\".toUTF8] .passive,
    .elem (some "el") (ref false .func) [[.refFunc (v "callee")]] .passive,
    fn "callee" (some (v "ft"), none) callee,
    fn "blocks" (none, some (named [("a b", .i32), ("q", .i64)] [.i64])) blocksExpanded
      [(some "tmp", .alias "int")],
    fn "hinted" (none, some (named [("p", .i32)] [.i32])) hinted,
    fn "operands" (none, some (named [("p", .i32)] [])) operands,
    fn "wrap" (none, some (named [("p", .i32)] [])) wrap]

#guard renderM .wax textModule == textWax
#guard renderM .plain textModule == textPlain
#guard bytesM {} textModule == textHex

/-! ## `tests/wax-full/encode/module.wat` (track T2's fixture) -/

def lim (min : Nat) (max : Option Nat := none) (shared := false) (pg : Option Nat := none) :
    Target.Limits := ⟨min, max, .i32, pg, shared⟩

def fBody : List TInstr :=
  [.block (some "out") none [.loop (some "again") none [
     lg (v "n"), .unOp (.i32 .eqz), .hinted { branch := some false } (.brIf (v "out")),
     lg (v "acc"), lg (v "n"), .binOp (.i32 .add), .localSet (v "acc"),
     lg (v "n"), i32c "1", .binOp (.i32 .sub), .localSet (v "n"), .br (v "again")]],
   i32c "0", .hinted { freq := some 35 } (.call (v "g")), .drop,
   lg (v "acc"), i32c "0", .tableGet (v "tr"),
   .hinted { targets := some [(v "f", 75)] } (.callRef (v "ft"))]

def initBody : List TInstr :=
  [.globalGet (v "a"), .globalGet (v "b"), .binOp (.i32 .add), .globalSet (v "gl"),
   .call (v "x"), i32c "0", i32c "0", i32c "2", .memoryInit (v "mem") (v "d1"),
   .dataDrop (v "d1"), .elemDrop (v "p")]

def nodeT : CompType TIdx String :=
  .struct #[(some "val", ⟨false, .value .i32⟩),
    (some "next", ⟨false, .value (.ref (ref true (.type (v "node"))))⟩)]

def moduleModule : Target.Text.Module where
  name := some "m"
  fields := [
    .types #[(some "ft", ⟨.func (sig [.i32] [.i32]), none, true, none, none⟩),
      (some "node", ⟨nodeT, none, false, none, none⟩)],
    .types (sub1 "v" (.func (sig [] []))),
    .import_ "env" "g" (some "g") (.func true (some (v "ft"), none)) [],
    .importGroup1 "env" [("a", some "a", .global ⟨false, .i32⟩), ("b", some "b", .global ⟨false, .i32⟩)],
    .importGroup1 "lib" [("x", some "x", .func false (some (v "v"), none)),
      ("y", some "ym", .memory (lim 1))],
    .import_ "tags" "e" (some "e") (.tag (none, some (sig [.i32] []))) [],
    .memory (some "mem") (lim 1 (some 4) true) none ["mem"],
    .memory (some "small") (lim 4096 none false (some 0)) none [],
    .table (some "t") ⟨lim 2, ref true .func⟩ .default [],
    .table (some "tr") ⟨lim 1, ref true (.type (v "ft"))⟩ (.expr [.refNull (.type (v "ft"))]) [],
    .tag (some "t2") (none, some (sig [.i64] [])) [],
    .global (some "gl") ⟨true, .i32⟩ [i32c "64"] [],
    .«export» "f" .func (v "f"),
    .«export» "t2" .tag (v "t2"),
    .start (v "init"),
    .elem none (ref false .func) [[.refFunc (v "f")], [.refFunc (v "g")]] (.active (n 0) [i32c "0"]),
    .elem (some "p") (ref true .func) [[.refFunc (v "f")], [.refNull .func]] .passive,
    .elem none (ref false .func) [[.refFunc (v "init")]] .declare,
    .elem none (ref true (.type (v "ft"))) [[.refFunc (v "f")]] (.active (v "tr") [i32c "0"]),
    .data (some "d0") [.str "hi".toUTF8] (.active (v "mem") [i32c "8"]),
    .data (some "d1") [.str ⟨#[0, 1]⟩] .passive,
    .data none [.str "z".toUTF8] (.active (v "small") [i32c "0"]),
    fn "f" (some (v "ft"), some (named [("n", .i32)] [.i32])) fBody
      [(some "acc", .i32), (some "tmp", .i32), (some "w", .i64)] [] (some ⟨3, some 127⟩),
    fn "init" (none, none) initBody]

#guard renderM .wax moduleModule ==
  moduleWax
#guard renderM .plain moduleModule ==
  modulePlain
#guard bytesM { compactImports := true } moduleModule ==
  moduleHex

/-! ## `tests/wax-full/encode/families.wat` (track T1's fixture)

`ref.func $id` in `$switching` is declared by nothing else, so upstream's `Declare_refs`
appends `(elem declare func $id)` before resolving; the bytes check that. -/

def unnamed (ps : List TValType) (rs : List TValType) : TFuncType := sig ps rs

def familiesModule : Target.Text.Module where
  fields := [
    .types #[(some "ft", ⟨.func (sig [.i32] [.i32]), none, true, none, none⟩),
      (some "ct", ⟨.cont (v "ft"), none, true, none, none⟩)],
    .types (sub1 "pt" (.struct #[(some "x", ⟨true, .value .i32⟩), (some "y", ⟨false, .packed .i8⟩)])),
    .types (sub1 "arr" (.array ⟨true, .value .i64⟩)),
    .types #[(some "obj", ⟨.struct #[(none, ⟨false, .value .i32⟩)], none, true, some (v "vt"), none⟩),
      (some "vt", ⟨.struct #[(none, ⟨false, .value (.ref (ref false (.type (v "ft"))))⟩)], none, true,
        none, some (v "obj")⟩)],
    .tag (some "yield") (none, some (sig [.i32] [.i32])) [],
    .tag (some "exn") (none, some (sig [.i32] [])) [],
    .memory (some "m") (lim 1 (some 2) true) none [],
    .memory (some "m64") ⟨1, none, .i64, none, false⟩ none [],
    .table (some "tb") ⟨lim 1, ref true .func⟩ .default [],
    fn "id" (some (v "ft"), none) [lg (n 0)],
    fn "switching" (none, some (named [("k", .ref (ref false (.type (v "ct"))))] [.i32])) switching,
    fn "wide" (none, some (unnamed [.i64, .i64, .i64, .i64] [.i64, .i64])) wide,
    fn "atomics" (none, some (named [("p", .i32)] [.i32])) atomics,
    fn "descriptors" (none, some (named [("v", .ref (ref false (.exact (v "vt"))))]
      [.ref (ref true (.type (v "obj")))])) descriptors,
    fn "gc" (none, some (named [("a", .ref (ref true (.type (v "arr")))), ("o", .ref (ref true .any))]
      [.i32])) gc,
    fn "exceptions" (none, some (unnamed [] [.i32])) exceptions,
    fn "simd" (none, some (named [("p", .i32)] [.i32])) simd,
    fn "numeric" (none, some (named [("p", .i32)] [.f64])) numeric,
    fn "hints" (none, some (named [("p", .i32)] [.i32])) hints]

#guard renderM .wax familiesModule == familiesWax
#guard renderM .plain familiesModule == familiesPlain
#guard bytesM {} familiesModule == familiesHex

/-! ## The Core 3.0 lexical image of complete renderings

For each module, `imageOf` reads the rendering with the formal lexer
(`Formats.SExpEncoding.Wat.sexpWatFullExec?`, sound for `sexpWat .core3` by
`Image.Thms.coreReading_sound`). The checks below show:
1. every plain rendering has a reading;
2. the reading ignores hints: stripping every hint and priority changes the text but not
   the reading;
3. a wax-mode rendering that uses an alias reads differently from the plain one. Under
   the Core 3.0 grammar, `(local $tmp (@type $int))` reads as `(local $tmp)`; a Wax
   extension is not Core WAT. -/

def image (mode : Mode) (m : Target.Text.Module) : Option Reading :=
  match imageOf mode m with
  | .ok r => r
  | .error _ => none

def fixtures : List Target.Text.Module := [textModule, familiesModule, moduleModule]

#guard fixtures.all fun m => (image .plain m).isSome
#guard fixtures.all fun m => image .plain m == image .plain (Hints.stripHints m)
#guard fixtures.all fun m => renderM .plain m != renderM .plain (Hints.stripHints m)
#guard (image .wax textModule).isSome && image .wax textModule != image .plain textModule
#guard image .wax moduleModule == image .plain moduleModule

/-! ## Reader requirements of the plain renderings

None of the three fixtures is plain Core 3.0 WAT. `text` needs a reader of three hint
annotations. `families` needs five post-3.0 proposals and branch hints. `module` needs
threads, custom descriptors and custom page sizes, the compact-import syntax, and all
four hint annotations. -/

def name : Proposal → String
  | .threads => "threads" | .stackSwitching => "stack-switching"
  | .wideArithmetic => "wide-arithmetic" | .customDescriptors => "custom-descriptors"
  | .customPageSizes => "custom-page-sizes" | .legacyExceptions => "legacy-exceptions"

def profile (opts : Options) (m : Target.Text.Module) : String :=
  match plainProfile opts m with
  | .ok p => s!"{p.proposals.map name} {p.compactImportSyntax} {p.annotations}"
  | .error e => "error: " ++ e

#guard profile {} textModule ==
  "[] false [metadata.code.instr_freq, metadata.code.call_targets, metadata.code.branch_hint]"
#guard profile {} familiesModule ==
  "[threads, stack-switching, wide-arithmetic, custom-descriptors, legacy-exceptions] false " ++
  "[metadata.code.branch_hint]"
#guard profile { compactImports := true } moduleModule ==
  "[threads, custom-descriptors, custom-page-sizes] true " ++
  "[metadata.code.branch_hint, metadata.code.instr_freq, metadata.code.call_targets, " ++
  "metadata.code.compilation_priority]"

/-! ## The `(@string …)` / `(@if …)` boundary (`tests/wax-full/text/boundary.wat`)

The module-level Wax extensions `(@string $g "…")` and `(@if c (@then …) (@else …))` are
printed in wax mode exactly as upstream prints them. Plain mode and the resolver reject
them, at the first one met. Upstream does the same for `(@if …)`: `--desugar` and binary
output both require `-D` to resolve it first. Upstream compiles `(@string …)`, while this
resolver rejects it: that is the remaining gap. The fixtures are:
- `boundaryModule`: the source.
- `specializedModule`: what `-D debug -D release=false` leaves. The `(@if …)` is gone and
  the `(@string …)` survives specialization.
- `desugaredModule`: what `--desugar` then leaves. The string is a global built by
  `array.new_fixed` over its bytes, which this resolver compiles byte-identically to
  upstream's binary of the source.

Under the Core 3.0 lexical grammar both extensions are annotations, so a standard
reader drops them without error. The Core reading of the wax-mode rendering equals that
of the module with those fields deleted. `modules.py` shows the consequence for
`wasm-tools`: the rendering fails to parse, because `$main` calls `$log`, which only the
`(@if …)` defines. -/

def logFn (k : String) : ModuleField := fn "log" (none, some (sig [] [.i32])) [i32c k] [] ["log"]
def mainFn : ModuleField := fn "main" (none, some (sig [] [.i32])) [.call (v "log")] [] ["main"]
def bytesT : ModuleField := .types (sub1 "bytes" (.array ⟨true, .packed .i8⟩))
def greeting : ModuleField := .stringGlobal "greeting" none ["hi"]
def debugIf : ModuleField :=
  .moduleIf (.and [.var "debug", .not (.var "release")]) [logFn "1"] (some [logFn "0"])

def boundaryModule : Target.Text.Module where
  fields := [bytesT, greeting, debugIf, mainFn]
def specializedModule : Target.Text.Module where
  fields := [bytesT, greeting, logFn "1", mainFn]
def desugaredModule : Target.Text.Module where
  fields := [bytesT,
    .global (some "greeting") ⟨false, .ref (ref false (.type (v "bytes")))⟩
      [i32c "104", i32c "105", .arrayNewFixed (v "bytes") 2] [],
    logFn "1", mainFn]

#guard renderM .wax boundaryModule == boundaryWax
#guard renderM .wax specializedModule == specializedWax
#guard renderM .plain desugaredModule == desugaredPlain
#guard bytesM {} desugaredModule == desugaredHex
-- The specialized, desugared module is plain Core 3.0 WAT: no proposal, no annotation.
#guard (plainProfile {} desugaredModule).toOption.map (·.isCore) == some true
-- Rejections: plain mode and the resolver stop at the first extension.
#guard renderM .plain boundaryModule == "error: (@string …) has no plain WAT form; desugar it first"
#guard renderM .plain { fields := [bytesT, debugIf, mainFn] } ==
  "error: (@if …) has no plain WAT form; specialize it first"
#guard bytesM {} boundaryModule == "error: (@string …) globals are not supported by this resolver"
#guard bytesM {} { fields := [bytesT, debugIf, mainFn] } ==
  "error: conditional annotations cannot be emitted to the binary format"
-- The remaining gap: `(@string …)` survives specialization, and upstream compiles it.
#guard bytesM {} specializedModule == "error: (@string …) globals are not supported by this resolver"
-- A Core 3.0 reader drops both extensions silently.
#guard (image .wax boundaryModule).isSome &&
  image .wax boundaryModule == image .wax { fields := [bytesT, mainFn] }

/-! ## Read back by the binary decoder

Each byte golden above, decoded again with `Binary.Decode.decodeModule`: the bytes are
byte-identical under `Decoded.reencode`, nothing is outside the shape, normalized or
kept aside; the metadata and encoding are the resolver's up to the decoder's normal form
(`Norm.metadata`, `Norm.encoding`); and the payload writes the same bytes as the
resolver's (the writer ignores type names, the only payload field the decoder erases). -/

def readsBack (opts : Options) (m : Target.Text.Module) : Bool :=
  match module_ opts m with
  | .error _ => false
  | .ok o => match Binary.outputBytes o with
    | .error _ => false
    | .ok b => match Binary.Decode.decodeModule b with
      | .error _ => false
      | .ok d =>
        d.outside.isEmpty && d.normalized.isEmpty && d.extras.isEmpty &&
        d.reencode.toOption.map (·.data) == some b.data &&
        d.output.metadata == Binary.Decode.Norm.metadata o &&
        d.output.encoding == Binary.Decode.Norm.encoding o.payload.imports.length o.encoding &&
        (Binary.moduleBytes d.output.payload).toOption.map (·.data) ==
          (Binary.moduleBytes o.payload).toOption.map (·.data)

#guard readsBack {} textModule
#guard readsBack { compactImports := true } moduleModule
#guard readsBack {} familiesModule
#guard readsBack {} desugaredModule

/-! ## Unresolved conditionals: module level and instruction level

Expected texts are `wax -f wat --unfold`, without comment lines, of
`tests/wax-full/cases/conditional/{items-else,export-guard}.wax` and of
`tests/wax-full/text/stmt-if.wax`, a statement-level `#[if]`, which upstream keeps as an
instruction-level `(@if …)` (`Instr.ifAnnotation`). Inside a conditional, upstream lays
fields and instructions out compactly. A field breaks over lines only when it is wider
than the margin, so `export-guard` stays on one line and `items-else` breaks. -/

def gi (n : String) (k : String) : ModuleField :=
  .global (some n) ⟨false, .i32⟩ [i32c k] []

def itemsElseModule : Target.Text.Module where
  fields := [.moduleIf (.var "debug")
    [gi "level" "3",
     fn "trace" (none, some (named [("x", .i32)] [.i32]))
       [lg (v "x"), .globalGet (v "level"), .binOp (.i32 .mul)] [] ["trace"]]
    (some [gi "level" "0",
      fn "trace" (none, some (named [("x", .i32)] [.i32])) [lg (v "x")] [] ["trace"],
      fn "quiet" (none, some (sig [] [.i32])) [.globalGet (v "level")] [] ["quiet"]])]

def exportGuardModule : Target.Text.Module where
  fields := [
    fn "add" (none, some (named [("x", .i32), ("y", .i32)] [.i32]))
      [lg (v "x"), lg (v "y"), .binOp (.i32 .add)] [] ["add"],
    .moduleIf (.not (.var "bootstrap")) [.«export» "add_alias" .func (v "add")] none]

def stmtIfModule : Target.Text.Module where
  fields := [fn "f" (none, some (named [("x", .i32)] [.i32]))
    [lg (v "x"), .localSet (v "y"),
     .ifAnnotation (.var "debug")
       [lg (v "y"), i32c "2", .binOp (.i32 .mul), .localSet (v "y")] none,
     .ifAnnotation (.var "fast")
       [lg (v "y"), i32c "1", .binOp (.i32 .add), .localSet (v "y")]
       (some [lg (v "y"), i32c "1", .binOp (.i32 .sub), .localSet (v "y")]),
     lg (v "y")]
    [(some "y", .i32)] ["f"]]

#guard renderM .wax itemsElseModule == itemsElseWax
#guard renderM .wax exportGuardModule == exportGuardWax
#guard renderM .wax stmtIfModule == stmtIfWax
-- Like upstream (`--desugar`, binary output), plain mode and the resolver refuse an
-- unresolved conditional at either level.
#guard renderM .plain stmtIfModule == "error: (@if …) has no plain WAT form; specialize it first"
#guard bytesM {} stmtIfModule ==
  "error: conditional annotations cannot be emitted to the binary format"

end

end Silmaril.Wasm.Wax.Full.Wat.ModuleTests
