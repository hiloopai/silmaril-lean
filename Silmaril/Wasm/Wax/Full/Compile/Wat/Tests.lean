module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Render.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs
public meta import Silmaril.Wasm.Wax.Full.Compile.Wat.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
public meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs

/-! # Golden tests of the text renderer and the resolver

The fixtures are `tests/wax-full/text/text.wat` (written for this track: type-index and
inline block types, implicit type uses, every hint annotation, named and quoted
identifiers, memory and table operands, literals) and `tests/wax-full/encode/families.wat`
(track T1's feature families). For each function, the expected text and bytes are what
`tests/wax-full/text/golden.py` prints from the reference compiler (`wax` v0.3.0, release
asset `wax-linux-x86_64`):

* `text`: the function's instructions as `wax -i wat -f wat --unfold` prints them;
* `bytes`: the function's instruction bytes in `wax --validate`'s binary, which
  `wasm-tools validate` 1.262.0 accepts with an explicit feature list (in the script
  invocation below);
* `hint`: the `metadata.code.*` entries, with offsets from the start of the body.

Each test builds the function's `TInstr` by hand, then checks that
1. `Wat.renderInstrs` prints exactly the reference text, and
2. `Text.resolveBody` followed by `Binary.Encode` writes exactly the reference bytes and
   hints, with the implicit types numbered as upstream numbers them.

The script also reports, per function, that `wasm-tools parse` (an independent reader)
turns the reference rendering into the same bytes: `reader same` for every function of
`text.wat` and for all but `switching` of `families.wat`, whose implicit block type the
two tools number differently (upstream appends implicit types in the order imports,
function declarations, bodies, …, tags; `wasm-tools` in textual order).

```sh
python3 -I tests/wax-full/text/golden.py WAX WASM_TOOLS tests/wax-full/text/text.wat \
  mvp,mutable-global,saturating-float-to-int,sign-extension,reference-types,multi-value,bulk-memory,simd,gc,exceptions,memory64,multi-memory,function-references
python3 -I tests/wax-full/text/golden.py WAX WASM_TOOLS tests/wax-full/encode/families.wat \
  mvp,mutable-global,saturating-float-to-int,sign-extension,reference-types,multi-value,bulk-memory,simd,relaxed-simd,gc,exceptions,legacy-exceptions,memory64,multi-memory,function-references,tail-call,threads,stack-switching,wide-arithmetic,custom-descriptors
```
-/

namespace Silmaril.Wasm.Wax.Full.Wat.Tests

public meta section

open Target Silmaril.Wasm.Wax.Full.Escape Silmaril.Wasm.Wax.Full.Resolve

/-! ## Helpers -/

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

def render (is : List TInstr) : String :=
  match renderInstrs is with
  | .ok s => s
  | .error e => "error: " ++ e

/-- Expected body lines, given without the function's own indentation. -/
def lines (ls : List String) : String := String.join (ls.map ("  " ++ · ++ "\n"))

def hintsStr (h : Hints Nat) : String :=
  (match h.branch with | some b => s!"branch {b} " | none => "") ++
  (match h.freq with | some f => s!"freq {f} " | none => "") ++
  (match h.targets with | some ts => s!"targets {ts} " | none => "")

/-- Encode resolved instructions: the hex bytes, then each hint with its offset. -/
def encode (is : List BInstr) : String :=
  match Binary.run (Binary.instrs is) with
  | .ok o => hex o.bytes.toList ++ String.join
      (o.hints.toList.map fun (off, h) => s!" @{off}: " ++ hintsStr h)
  | .error e => "error: " ++ e

/-- Resolve and encode several bodies in order, threading the type-use state; then
the implicit types appended. -/
def resolveAll (st : TypeUses) (bodies : List (Env × List TInstr)) : List String :=
  let rec go (st : TypeUses) : List (Env × List TInstr) → List String
    | [] => [s!"implicit {st.added.size} from {st.next - st.added.size}"]
    | (env, is) :: rest =>
      match resolveBody env st is with
      | .ok (bs, st') => encode bs :: go st' rest
      | .error e => ["error: " ++ e]
  go st bodies

def v (s : String) : TIdx := .id s
def n (i : Nat) : TIdx := .num i
def lg (x : TIdx) : TInstr := .localGet x
def i32c (l : String) : TInstr := .const (.i32 l)
def i64c (l : String) : TInstr := .const (.i64 l)
def f32c (l : String) : TInstr := .const (.f32 l)
def f64c (l : String) : TInstr := .const (.f64 l)
def ref (null : Bool) (h : Target.HeapType TIdx) : Target.RefType TIdx := ⟨null, h⟩
def ma (offset align : Nat) : MemArg := ⟨offset, align⟩
def sig (ps : List TValType) (rs : List TValType) : TFuncType :=
  ⟨(ps.map ((none : Option String), ·)).toArray, rs.toArray⟩
def resT (t : TValType) : Option (Target.BlockType Spelling.text) :=
  some (.typeUse (none, some (sig [] [t])))
def shuffle (lanes : List Nat) : TV128 := ⟨.i8x16, lanes.map toString⟩
def sp (names : List (Option String)) : Space := names.toArray

/-- Pre-resolve the type-use state: intern signatures in order (function declarations,
which upstream resolves before the bodies). -/
def intern (env : Env) (st : TypeUses) (sigs : List TFuncType) : TypeUses :=
  sigs.foldl (fun st s =>
    match (Resolve.typeUse env (none, some s)).run st with
    | .ok (_, st') => st'
    | .error _ => st) st

/-! ## `text.wat` -/

def tTypes : Space := sp [some "ft", some "bt", some "st"]
def tFt : BFuncType := ⟨#[(none, .i32)], #[.i32]⟩
def tBt : BFuncType := ⟨#[(none, .i32), (none, .i64)], #[.i64]⟩

def tEnv (locals : List (Option String)) : Env :=
  { types := tTypes
    funcs := sp [some "callee", some "blocks", some "hinted", some "operands"]
    tables := sp [some "t", some "t2"]
    memories := sp [some "m", some "mem two"]
    globals := sp [some "g"]
    tags := sp [some "e"]
    datas := sp [some "d", some "utf8 ok"]
    elems := sp [some "el"]
    locals := sp locals
    fields := [(2, sp [some "x", some "y z"])]
    aliases := [("int", .i32)]
    funcTypes := [(0, tFt), (1, tBt)] }

def callee : List TInstr := [lg (n 0)]

#guard render callee == lines ["local.get 0"]

def blocks : List TInstr :=
  [lg (v "a b"), lg (v "q"),
   .block none (some (.typeUse (some (v "bt"), none))) [.drop, .drop, i64c "5"],
   lg (n 0),
   .block none (some (.typeUse (none, some (sig [.i64, .i32] [.i64])))) [.drop],
   .loop (some "l") (resT (.alias "int")) [i32c "1", .brIf (v "l"), i32c "2"],
   .localSet (v "tmp"), lg (v "tmp"),
   i32c "0", .callIndirect (v "t2") (some (v "ft"), none),
   i32c "1", .callIndirect (n 0) (none, some (sig [.i32] [.i32])),
   .drop]

#guard render blocks == lines
  ["local.get $\"a b\"", "local.get $q", "block (type $bt)", "  drop", "  drop",
   "  i64.const 5", "end", "local.get 0", "block (param i64 i32) (result i64)", "  drop",
   "end", "loop $l (result (@type $int))", "  i32.const 1", "  br_if $l", "  i32.const 2",
   "end", "local.set $tmp", "local.get $tmp", "i32.const 0", "call_indirect $t2 (type $ft)",
   "i32.const 1", "call_indirect (param i32) (result i32)", "drop"]

/-- The reference prints the loop's type as `(result i32)`: the text parser expands the
alias before printing. With the alias expanded first, the rendering is identical. -/
def blocksExpanded : List TInstr :=
  blocks.map fun
    | .loop l _ b => .loop l (resT .i32) b
    | i => i

#guard render blocksExpanded == lines
  ["local.get $\"a b\"", "local.get $q", "block (type $bt)", "  drop", "  drop",
   "  i64.const 5", "end", "local.get 0", "block (param i64 i32) (result i64)", "  drop",
   "end", "loop $l (result i32)", "  i32.const 1", "  br_if $l", "  i32.const 2",
   "end", "local.set $tmp", "local.get $tmp", "i32.const 0", "call_indirect $t2 (type $ft)",
   "i32.const 1", "call_indirect (param i32) (result i32)", "drop"]

def hinted : List TInstr :=
  [lg (v "p"),
   .hinted { freq := some 34 } (.call (v "callee")),
   .hinted { freq := some 16 } (.call (v "callee")),
   .hinted { freq := some 0 } (.call (v "callee")),
   .hinted { freq := some 127 } (.block none none [.nop]),
   .drop, lg (v "p"), i32c "0",
   .hinted { targets := some [(v "callee", 73), (n 0, 5)] }
     (.callIndirect (n 0) (some (v "ft"), none)),
   .drop,
   .block (some "b") none [lg (v "p"), .hinted { branch := some false } (.brIf (v "b"))],
   lg (v "p"),
   .hinted { branch := some true } (.if none (resT .i32) [i32c "1"] [i32c "2"])]

#guard render hinted == lines
  ["local.get $p",
   "(@metadata.code.instr_freq (freq 4)) call $callee",
   "(@metadata.code.instr_freq \"\\10\") call $callee",
   "(@metadata.code.instr_freq (never_opt)) call $callee",
   "(@metadata.code.instr_freq (always_opt))", "block", "  nop", "end",
   "drop", "local.get $p", "i32.const 0",
   "(@metadata.code.call_targets (target $callee 0.73) (target 0 0.05))",
   "call_indirect (type $ft)", "drop",
   "block $b", "  local.get $p", "  (@metadata.code.branch_hint \"\\00\") br_if $b", "end",
   "local.get $p", "(@metadata.code.branch_hint \"\\01\")", "if (result i32)", "  i32.const 1",
   "else", "  i32.const 2", "end"]

def operands : List TInstr :=
  [i64c "0", lg (v "p"), .store (v "mem two") (ma 8 2) .i32,
   lg (v "p"), .load (n 0) (ma 0 4) .i32, .drop,
   lg (v "p"), .loadS (n 0) (ma 1 1) .i64 .w8 .unsigned, .drop,
   i32c "0", i32c "0", i32c "1", .memoryInit (v "m") (v "d"),
   i32c "0", i64c "0", i32c "1", .memoryCopy (v "m") (v "mem two"),
   .dataDrop (v "utf8 ok"),
   i32c "0", i32c "0", i32c "1", .tableInit (v "t2") (v "el"),
   i32c "0", i32c "0", i32c "0", .tableCopy (n 0) (n 0),
   .elemDrop (v "el"),
   .tableSize (v "t"), .drop,
   .structNewDefault (v "st"), .structGet none (v "st") (v "y z"), .drop,
   i32c "0x10", .globalSet (v "g"),
   f64c "-0x1.8p+1", .drop,
   f32c "nan:0x200000", .drop,
   .vecConst ⟨.f32x4, ["1.5", "-0", "inf", "0x1p-149"]⟩, .drop,
   i32c "-1", .throw (v "e")]

#guard render operands == lines
  ["i64.const 0", "local.get $p", "i32.store $\"mem two\" offset=8 align=2",
   "local.get $p", "i32.load", "drop", "local.get $p", "i64.load8_u offset=1", "drop",
   "i32.const 0", "i32.const 0", "i32.const 1", "memory.init $m $d",
   "i32.const 0", "i64.const 0", "i32.const 1", "memory.copy $m $\"mem two\"",
   "data.drop $\"utf8 ok\"", "i32.const 0", "i32.const 0", "i32.const 1", "table.init $t2 $el",
   "i32.const 0", "i32.const 0", "i32.const 0", "table.copy", "elem.drop $el",
   "table.size $t", "drop", "struct.new_default $st", "struct.get $st $\"y z\"", "drop",
   "i32.const 0x10", "global.set $g", "f64.const -0x1.8p+1", "drop",
   "f32.const nan:0x200000", "drop", "v128.const f32x4 1.5 -0 inf 0x1p-149", "drop",
   "i32.const -1", "throw $e"]

/-- Line filling at the 78-column margin: the branch table wraps between labels at the
same indentation; the call-target annotation, wider than the line, is broken one target
per line, and the instruction follows its closing parenthesis. -/
def wrap : List TInstr :=
  let ls := [v "a0", v "a1", v "a2", v "a3"]
  [.block (some "a0") none [.block (some "a1") none [.block (some "a2") none
     [.block (some "a3") none [lg (v "p"), .brTable (ls ++ ls ++ ls ++ ls) (v "a0")]]]],
   lg (v "p"), i32c "0",
   .hinted { targets := some [(v "callee", 25), (v "blocks", 25), (v "hinted", 25),
       (v "operands", 25)] }
     (.callIndirect (n 0) (some (v "ft"), none)),
   .drop]

#guard render wrap == lines
  ["block $a0", "  block $a1", "    block $a2", "      block $a3", "        local.get $p",
   "        br_table $a0 $a1 $a2 $a3 $a0 $a1 $a2 $a3 $a0 $a1 $a2 $a3 $a0 $a1 $a2",
   "        $a3 $a0", "      end", "    end", "  end", "end", "local.get $p", "i32.const 0",
   "(@metadata.code.call_targets", "  (target $callee 0.25)", "  (target $blocks 0.25)",
   "  (target $hinted 0.25)", "  (target $operands 0.25)) call_indirect (type $ft)", "drop"]

/-- Upstream's numbering: three explicit types, `$ft` and `$bt` reusable; the function
declarations intern `(param i32)` as type 3; the bodies then add the block type
`(param i64 i32) (result i64)` as type 4. (The tag `(param i32)` reuses 3 later.) -/
def textStart : TypeUses :=
  intern (tEnv []) (TypeUses.ofTypes 3 [(0, tFt), (1, tBt)])
    [sig [.i32, .i64] [.i64], sig [.i32] [.i32], sig [.i32] []]

#guard resolveAll textStart
  [(tEnv [none], callee),
   (tEnv [some "a b", some "q", some "tmp"], blocks),
   (tEnv [some "p"], hinted),
   (tEnv [some "p"], operands),
   (tEnv [some "p"], wrap)] ==
  ["2000",
   "2000200102011a1a42050b200002041a0b037f41010d0041020b21022002410011000141011100001a",
   "20001000100010000240010b1a200041001100001a024020000d000b2000047f41010541020b" ++
     " @2: freq 34  @4: freq 16  @6: freq 0  @8: freq 127 " ++
     " @17: targets [(0, 73), (0, 5)]  @25: branch false  @30: branch true ",
   "420020003641010820002802001a20003100011a410041004101fc080000410042004101fc0a0001fc0901" ++
     "410041004101fc0c0001410041004100fc0e0000fc0d00fc10001afb0102fb0202011a41102400440000" ++
     "0000000008c01a430000a07f1afd0c0000c03f000000800000807f010000001a417f0800",
   "024002400240024020000e1003020100030201000302010003020100030b0b0b0b200041001100001a" ++
     " @37: targets [(0, 25), (1, 25), (2, 25), (3, 25)] ",
   "implicit 2 from 3"]

/-! The reference hint offsets (`golden.py`) count from the start of the body, whose
locals vector is one byte here: `instr_freq` at 3, 5, 7, 9, `call_targets` at 18
(payload `00490005`: function 0 at 73%, function 0 at 5%), `branch_hint` at 26 (`00`)
and 31 (`01`). The encoder's offsets above are one less: they count from the first
instruction. -/

/-! ## `families.wat` (track T1's fixture) -/

def fEnv (locals : List (Option String)) : Env :=
  { types := sp [some "ft", some "ct", some "pt", some "arr", some "obj", some "vt"]
    funcs := sp [some "id", some "switching", some "wide", some "atomics", some "descriptors",
      some "gc", some "exceptions", some "simd", some "numeric", some "hints"]
    tables := sp [some "tb"]
    memories := sp [some "m", some "m64"]
    tags := sp [some "yield", some "exn"]
    locals := sp locals
    fields := [(2, sp [some "x", some "y"])]
    funcTypes := [(0, tFt)] }

def switching : List TInstr :=
  [.block (some "h") (some (.typeUse (none, some (sig [] [.i32, .ref (ref false (.type (v "ct")))]))))
     [i32c "7", lg (v "k"), .resume (v "ct") [.onLabel (v "yield") (v "h")], .return],
   .drop, .drop, .refFunc (v "id"), .contNew (v "ct"), .drop, i32c "1", .suspend (v "yield")]

#guard render switching == lines
  ["block $h (result i32 (ref $ct))", "  i32.const 7", "  local.get $k",
   "  resume $ct (on $yield $h)", "  return", "end", "drop", "drop", "ref.func $id",
   "cont.new $ct", "drop", "i32.const 1", "suspend $yield"]

def wide : List TInstr :=
  [lg (n 0), lg (n 1), lg (n 2), lg (n 3), .add128, lg (n 2), lg (n 3), .sub128, .drop, .drop,
   lg (n 0), lg (n 1), .mulWide .signed, .drop, .drop, lg (n 0), lg (n 1), .mulWide .unsigned]

#guard render wide == lines
  ["local.get 0", "local.get 1", "local.get 2", "local.get 3", "i64.add128", "local.get 2",
   "local.get 3", "i64.sub128", "drop", "drop", "local.get 0", "local.get 1", "i64.mul_wide_s",
   "drop", "drop", "local.get 0", "local.get 1", "i64.mul_wide_u"]

def atomics : List TInstr :=
  [lg (v "p"), i32c "1", .atomic (v "m") (.rmw .add .i32 none) (ma 0 4), .drop,
   lg (v "p"), i64c "1", i64c "2", .atomic (v "m") (.rmw .cmpxchg .i64 (some .w16)) (ma 8 2),
   .drop,
   lg (v "p"), i32c "3", .atomic (v "m") (.store .i32 (some .w8)) (ma 0 1),
   .atomicFence,
   lg (v "p"), i32c "1", .atomic (v "m") .notify (ma 0 4), .drop,
   lg (v "p"), i32c "0", i64c "-1", .atomic (v "m") (.wait .i32) (ma 0 4)]

#guard render atomics == lines
  ["local.get $p", "i32.const 1", "i32.atomic.rmw.add $m", "drop", "local.get $p",
   "i64.const 1", "i64.const 2", "i64.atomic.rmw16.cmpxchg_u $m offset=8", "drop",
   "local.get $p", "i32.const 3", "i32.atomic.store8 $m", "atomic.fence", "local.get $p",
   "i32.const 1", "memory.atomic.notify $m", "drop", "local.get $p", "i32.const 0",
   "i64.const -1", "memory.atomic.wait32 $m"]

def descriptors : List TInstr :=
  [i32c "1", lg (v "v"), .structNewDesc (v "obj"), .refGetDesc (v "obj"), .drop,
   .refNull .none, lg (v "v"), .refCastDescEq (ref true (.type (v "obj")))]

#guard render descriptors == lines
  ["i32.const 1", "local.get $v", "struct.new_desc $obj", "ref.get_desc $obj", "drop",
   "ref.null none", "local.get $v", "ref.cast_desc_eq (ref null $obj)"]

def gc : List TInstr :=
  [i32c "1", i32c "2", .structNew (v "pt"), .structGet (some .signed) (v "pt") (v "y"), .drop,
   lg (v "a"), i32c "0", i64c "-5", .arraySet (v "arr"),
   i64c "1", i64c "2", .arrayNewFixed (v "arr") 2, .drop,
   .block (some "l") (resT (.ref (ref false .i31)))
     [lg (v "o"), .brOnCast (v "l") (ref true .any) (ref false .i31), .drop, i32c "0", .refI31],
   .drop, lg (v "o"), .refCast (ref false .i31), .i31Get .unsigned]

#guard render gc == lines
  ["i32.const 1", "i32.const 2", "struct.new $pt", "struct.get_s $pt $y", "drop",
   "local.get $a", "i32.const 0", "i64.const -5", "array.set $arr", "i64.const 1",
   "i64.const 2", "array.new_fixed $arr 2", "drop", "block $l (result (ref i31))",
   "  local.get $o", "  br_on_cast $l anyref (ref i31)", "  drop", "  i32.const 0",
   "  ref.i31", "end", "drop", "local.get $o", "ref.cast (ref i31)", "i31.get_u"]

def exceptions : List TInstr :=
  [.block (some "c") (resT .i32)
     [.tryTable none none [.catch (v "exn") (v "c")] [i32c "4", .throw (v "exn")], .unreachable],
   .try none (resT .i32) [i32c "1"] [(v "exn", [])] (some [i32c "2"]),
   .binOp (.i32 .add)]

#guard render exceptions == lines
  ["block $c (result i32)", "  try_table", "    (catch $exn $c)", "    i32.const 4",
   "    throw $exn", "  end", "  unreachable", "end", "try (result i32)", "  i32.const 1",
   "catch $exn", "catch_all", "  i32.const 2", "end", "i32.add"]

def simd : List TInstr :=
  [.vecConst ⟨.i32x4, ["1", "2", "3", "4"]⟩, i64c "0", .vecLoad (v "m64") .load128 (ma 16 16),
   .vecBinOp (.add .i32x4), f32c "1.5", .vecSplat .f32x4, f32c "2", .vecSplat .f32x4,
   f32c "3", .vecSplat .f32x4, .vecTernOp (.relaxedMAdd .f32),
   .vecShuffle (shuffle [0, 17, 2, 19, 4, 21, 6, 23, 8, 25, 10, 27, 12, 29, 14, 31]),
   .vecExtract .i8x16 (some .unsigned) 3,
   .vecConst ⟨.i64x2, ["0", "-1"]⟩, .vecTest (.allTrue .i32x4), .binOp (.i32 .add)]

#guard render simd == lines
  ["v128.const i32x4 1 2 3 4", "i64.const 0", "v128.load $m64 offset=16", "i32x4.add",
   "f32.const 1.5", "f32x4.splat", "f32.const 2", "f32x4.splat", "f32.const 3", "f32x4.splat",
   "f32x4.relaxed_madd", "i8x16.shuffle 0 17 2 19 4 21 6 23 8 25 10 27 12 29 14 31",
   "i8x16.extract_lane_u 3", "v128.const i64x2 0 -1", "i32x4.all_true", "i32.add"]

def numeric : List TInstr :=
  [lg (v "p"), f64c "-2.5", .unOp (.i32 (.truncSat .f64 .signed)), .i64ExtendI32 .unsigned,
   .storeS (v "m") (ma 4 4) .i64 .w32,
   i64c "3", .loadS (v "m64") (ma 0 1) .i64 .w16 .signed, .unOp (.f64 (.convert .i64 .signed))]

#guard render numeric == lines
  ["local.get $p", "f64.const -2.5", "i32.trunc_sat_f64_s", "i64.extend_i32_u",
   "i64.store32 $m offset=4", "i64.const 3", "i64.load16_s $m64 align=1", "f64.convert_i64_s"]

def hints : List TInstr :=
  [.block (some "b") none [lg (v "p"), .hinted { branch := some true } (.brIf (v "b"))],
   lg (v "p"),
   .hinted { branch := some false } (.if none (resT .i32) [i32c "1"] [i32c "2"])]

#guard render hints == lines
  ["block $b", "  local.get $p", "  (@metadata.code.branch_hint \"\\01\") br_if $b", "end",
   "local.get $p", "(@metadata.code.branch_hint \"\\00\")", "if (result i32)", "  i32.const 1",
   "else", "  i32.const 2", "end"]

/-- Upstream's numbering for `families.wat`: six explicit types, none reusable (`$ft` is
in a recursion group); the function declarations add types 6 to 12, reusing 8 for
`$simd` and `$hints`; the bodies add the block type of `$switching` as 13. -/
def familiesStart : TypeUses :=
  let ct := (Target.ValType.ref (ref false (.type (v "ct"))) : TValType)
  intern (fEnv []) (TypeUses.ofTypes 6 [])
    [sig [ct] [.i32], sig [.i64, .i64, .i64, .i64] [.i64, .i64], sig [.i32] [.i32],
     sig [.ref (ref false (.exact (v "vt")))] [.ref (ref true (.type (v "obj")))],
     sig [.ref (ref true (.type (v "arr"))), .ref (ref true .any)] [.i32],
     sig [] [.i32], sig [.i32] [.i32], sig [.i32] [.f64], sig [.i32] [.i32]]

#guard resolveAll familiesStart
  [(fEnv [none], [lg (n 0)]),
   (fEnv [some "k"], switching),
   (fEnv [none, none, none, none], wide),
   (fEnv [some "p"], atomics),
   (fEnv [some "v"], descriptors),
   (fEnv [some "a", some "o"], gc),
   (fEnv [], exceptions),
   (fEnv [some "p"], simd),
   (fEnv [some "p"], numeric),
   (fEnv [some "p"], hints)] ==
  ["2000",
   "020d41072000e301010000000f0b1a1ad200e0011a4101e200",
   "2000200120022003fc1320022003fc141a1a20002001fc151a1a20002001fc16",
   "20004101fe1e02001a200042014202fe4d01081a20004103fe190000fe030020004101fe0002001a20004100" ++
     "427ffe010200",
   "41012000fb2004fb22041ad0712000fb2404",
   "41014102fb0002fb0302011a20004100427bfb0e0342014202fb0803021a02646c2001fb1801006e6c1a4100" ++
     "fb1c0b1a2001fb166cfb1e",
   "027f1f4001000100410408010b000b067f410107011941020b6a",
   "fd0c010000000200000003000000040000004200fd00440110fdae01430000c03ffd134300000040fd1343" ++
     "00004040fd13fd8502fd0d001102130415061708190a1b0c1d0e1ffd1603fd0c0000000000000000ffff" ++
     "fffffffffffffda3016a",
   "20004400000000000004c0fc02ad3e0204420332400100b9",
   "024020000d000b2000047f41010541020b @4: branch true  @9: branch false ",
   "implicit 8 from 6"]

/-! ## Type and annotation spellings -/

#guard recType #[(some "ft", ⟨.func (sig [.i32] [.i32]), none, true, none, none⟩),
    (some "ct", ⟨.cont (v "ft"), none, true, none, none⟩)] ==
  "(rec (type $ft (func (param i32) (result i32))) (type $ct (cont $ft)))"
#guard subType (some "st")
    ⟨.struct #[(some "x", ⟨true, .value .i32⟩), (some "y z", ⟨false, .value .i64⟩)],
      none, true, none, none⟩ ==
  "(type $st (struct (field $x (mut i32)) (field $\"y z\" i64)))"
#guard subType (some "obj") ⟨.struct #[(none, ⟨false, .value .i32⟩)], none, true,
    some (v "vt"), none⟩ == "(type $obj (descriptor $vt) (struct (field i32)))"
#guard subType (some "vt") ⟨.struct #[(none, ⟨false, .value (.ref (ref false (.type (v "ft")))) ⟩)],
    none, true, none, some (v "obj")⟩ == "(type $vt (describes $obj) (struct (field (ref $ft))))"
#guard subType none ⟨.func (sig [] []), some (n 3), false, none, none⟩ ==
  "(type (sub 3 (func)))"
#guard featureAnnotation "custom-descriptors" == "(@feature \"custom-descriptors\")"
#guard typeAliasDef "int" .i32 == "(@type $int i32)"
#guard limits ⟨1, some 2, .i64, none, false⟩ == ["i64", "1", "2"]
#guard limits ⟨1, some 2, .i32, none, true⟩ == ["1", "2", "shared"]
#guard limits ⟨1, none, .i32, some 0, false⟩ == ["1", "(pagesize 1)"]
#guard priorityHint ⟨1, some 127⟩ ==
  "(@metadata.code.compilation_priority (priority 1) (run_once))"
#guard priorityHint ⟨2, some 10⟩ ==
  "(@metadata.code.compilation_priority (priority 2) (optimization 10))"

/-! Non-text bytes and string escapes, as the reference prints the data segments of
`text.wat`: binary data entirely as `\hh`, valid UTF-8 readable. -/
#guard Escape.quoteBytes ⟨#[0, 1, 0x74, 0x65, 0x78, 0x74, 0xff]⟩ ==
  "\"\\00\\01\\74\\65\\78\\74\\ff\""
#guard Escape.quote "héllo\n\"q\"\\" == "\"héllo\\n\\\"q\\\"\\\\\""
#guard Escape.quote "tab\tbell\x07" == "\"\\74\\61\\62\\09\\62\\65\\6c\\6c\\07\""
#guard Escape.idSpelling "mem two" == "$\"mem two\""
#guard Escape.idSpelling "a.b!c" == "$a.b!c"
#guard Escape.idSpelling "" == "$\"\""
#guard Escape.idSpelling "é" == "$\"é\""

/-! ## Rejections -/

def resolveErr (env : Env) (is : List TInstr) : String :=
  match resolveBody env (TypeUses.ofTypes 3 []) is with
  | .ok _ => "ok"
  | .error e => e

#guard resolveErr (tEnv []) [lg (v "nope")] == "unknown local $nope"
#guard resolveErr { tEnv [] with locals := sp [some "x", some "x"] } [lg (v "x")] ==
  "local $x is bound more than once"
#guard resolveErr (tEnv []) [.br (v "nowhere")] == "unknown label $nowhere"
#guard resolveErr (tEnv []) [.callIndirect (n 0) (some (v "ft"), some (sig [] []))] ==
  "inline signature does not match type 0"
#guard resolveErr (tEnv []) [i32c "4294967296"] == "not an i32 literal: 4294967296"
#guard resolveErr (tEnv []) [f32c "one"] == "not a floating-point literal: one"

/-! Literals the text format rejects but the reference compiler accepts (corpus cases
`literals/{float-f64-overflow,int-huge-to-f64-overflow,nan-zero-payload,nan-payload-overflow}`):
the reference's binary has `f64.const inf` (`44 000000000000f07f`) for each. -/
def constBytes (c : TConst) : String :=
  match resolveBody (tEnv []) (TypeUses.ofTypes 3 []) [.const c] with
  | .ok (bs, _) => encode bs
  | .error e => "error: " ++ e

#guard constBytes (.f64 "1.8e308") == "44000000000000f07f"
#guard constBytes (.f64 ("0x1" ++ String.join (List.replicate 64 "_0000"))) == "44000000000000f07f"
#guard constBytes (.f64 "nan:0x0") == "44000000000000f07f"
#guard constBytes (.f64 "nan:0x10_0000_0000_0000") == "44000000000000f07f"
#guard constBytes (.f64 "-1.8e308") == "44000000000000f0ff"
#guard constBytes (.f32 "1e39") == "430000807f"
-- In range, the text format's reader decides, as before.
#guard constBytes (.f64 "nan:0x8000000000001") == "44010000000000f87f"
#guard constBytes (.f64 "-2.5") == "4400000000000004c0"
#guard resolveErr { tEnv [] with aliases := [("a", .alias "b"), ("b", .alias "a")] }
    [.select (some [.alias "a"])] == "type alias $b is cyclic"
#guard render [.unOp (.i32 (.extendS .w32))] == "error: no such instruction: scalar unary operator"
#guard render [.vecBinOp (.mul .i8x16)] == "error: no such instruction: vector binary operator"
#guard render [.vecTest (.allTrue .f32x4)] == "error: no such instruction: vector test"
#guard render [.vecConst ⟨.i32x4, ["1"]⟩] == "error: v128 literal of shape i32x4 has 1 components"

/-! Block-type normalization agrees with the parser's abbreviations and is idempotent. -/
def btShape : Option (Target.BlockType Spelling.text) → String
  | none => "none"
  | some (.valType t) => s!"valType {repr t}"
  | some (.typeUse t) => s!"typeUse {repr t}"

#guard btShape (normBlockType (some (.typeUse (none, some (sig [] []))))) == "none"
#guard btShape (normBlockType (resT .i64)) == "valType Silmaril.Wasm.Wax.Full.Target.ValType.i64"
#guard btShape (normBlockType (normBlockType (resT .i64))) == btShape (normBlockType (resT .i64))

end

end Silmaril.Wasm.Wax.Full.Wat.Tests
