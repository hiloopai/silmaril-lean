module

import Silmaril.Wasm.Wax.Full.Compile.Lower.Simd.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs
import Silmaril.Wasm.Tools.Wast.Json.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Simd.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
meta import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs
meta import Silmaril.Wasm.Tools.Wast.Json.Defs

/-! # Tests of the SIMD value lane, end to end

Each body is elaborated (`Elab.Simd.elab?`), lowered (`Lower.Simd.lower?`), resolved and
encoded (`Binary.Encode`). The bytes are compared with those of the reference compiler
(`wax` v0.3.0, release asset `wax-linux-x86_64`), as printed by

```sh
python3 -I tests/wax-full/encode/golden.py path/to/wax-linux-x86_64 path/to/wasm-tools \
  tests/wax-full/simd/ops.wax     # and tests/wax-full/simd/extra.wax
```

which also validates the reference binary (`wasm-tools validate --features all`).

* **Every op.** `tests/wax-full/simd/ops.wax` has one function per method in
  `Elab.Simd.Kind.all` that exists in WebAssembly (232 of 234). Each takes its operands as
  parameters `p0, p1, …` and uses the largest valid lane index; the shuffle uses
  `0, 17, 2, 19, …, 31`. `opsGolden` is the reference output; the test rebuilds every
  function from the table and compares, so a wrong name, signature, opcode or immediate
  fails. The two that do not exist are rejected (upstream crashes on them).
* **Constants and immediates** (`extra.wax`): every shape, with lanes at both ends of their
  range, hex, `_`, `inf`, `-nan`, `nan:0x4`; literal operands settled by the op; hex lane
  indices; chains; a constant as a receiver.
* **Rejections** (`tests/wax-full/simd/reject/`, each also rejected by the reference).

Constants are resolved with the shared WAT literal readers (`Tools.Wast.intLit?`,
`floatLitFast?`, `natLit?`), as the `Target.Text` resolver does. The dispatcher wiring
is the shared one (`Elab.elabWith`/`Lower.lowerWith`), with this lane registered before the
integrator's control and calls lanes.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.SimdTests

meta section

open Target Elab

def l : Loc := ⟨0, 0⟩
def e (d : InstrDesc Loc) : Instr Loc := .mk d l {}
def id (s : String) : Ident := ⟨s, l⟩
def get (s : String) : Instr Loc := e (.get (id s))
def int (s : String) : Instr Loc := e (.int s)
def flt (s : String) : Instr Loc := e (.float s)
def neg (a : Instr Loc) : Instr Loc := e (.unOp ⟨.neg, l⟩ a)
def call (recv : Instr Loc) (meth : String) (args : List (Instr Loc)) : Instr Loc :=
  e (.call (e (.structGet recv (id meth))) args)
def v128 (member : String) (args : List (Instr Loc)) : Instr Loc :=
  e (.call (e (.path (id "v128") (id member))) args)

/-! ## The dispatcher

The shared dispatcher (`Elab.elabWith`, `Lower.lowerWith`), with the lanes in the registry
order of #7730: control, numeric methods, memory, **SIMD**, handlers, direct calls. -/

def elabLanes : List ElabLane :=
  [Elab.Control.lane, Elab.Methods.lane, Elab.Memory.lane, Elab.Simd.lane, Elab.Handlers.lane,
   Elab.DirectCall.lane]
def lowerLanes : List LowerLane :=
  [Lower.Control.lane, Lower.Methods.lane, Lower.Memory.lane, Lower.Simd.lane, Lower.Handlers.lane,
   Lower.DirectCall.lane]

def elabT (i : Instr Loc) : ElabM TypedInstr := Elab.elabWith { lanes := elabLanes } i
def lowerT (i : TypedInstr) : LowerM (List TInstr) := Lower.lowerWith lowerLanes i

def elabFuncT (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : ElabM (List TypedInstr) := withScope do
  for (n, t) in params do
    bindLocal n (← fresh (.valtype (← resolveValType l t))) l
  let body' ← body.mapM elabT
  let stack := body'.foldl (fun acc j => acc ++ j.info.cells) #[]
  unless stack.size == results.length do
    fail l s!"the body leaves {stack.size} values, the function returns {results.length}"
  for (c, r) in stack.toList.zip results do
    check l c (← resolveValType l r)
  return body'

/-! ## Resolving and encoding -/

def le (n v : Nat) : List UInt8 := (List.range n).map fun i => (v / 256 ^ i % 256).toUInt8

def intBits (n : Nat) (s : String) : Except String Nat :=
  match Silmaril.Wasm.Tools.Wast.intLit? n s with
  | some b => .ok b.toNat | none => .error s!"not an i{n} literal: {s}"

def floatBits (t : Silmaril.Wasm.FloatType) (s : String) : Except String Nat :=
  match Silmaril.Wasm.Tools.Wast.floatLitFast? t s with
  | some b => .ok b.toNat | none => .error s!"not a float literal: {s}"

/-- `V128.to_string`, as the `Target.Text` resolver reads a constant. -/
def v128Bytes (v : TV128) : Except String ByteArray := do
  let (width, read) : Nat × (String → Except String Nat) := match v.shape with
    | .i8x16 => (1, intBits 8) | .i16x8 => (2, intBits 16) | .i32x4 => (4, intBits 32)
    | .i64x2 => (8, intBits 64) | .f32x4 => (4, floatBits .f32) | .f64x2 => (8, floatBits .f64)
  let bytes ← v.lanes.mapM fun c => do pure (le width (← read c))
  pure ⟨bytes.flatten.toArray⟩

def shuffleBytes (v : TV128) : Except String ByteArray := do
  let ls ← v.lanes.mapM fun c => match Silmaril.Wasm.Tools.Wast.natLit? 8 c with
    | some n => .ok n.toUInt8 | none => .error s!"not a lane index: {c}"
  pure ⟨ls.toArray⟩

def position (names : List String) : TIdx → Except String Nat
  | .num n => .ok n
  | .id s => match names.idxOf? s with
    | some k => .ok k | none => .error s!"unresolved ${s}"

/-- Name resolution for the instructions these tests produce. -/
def resolve (locals : List String) : TInstr → Except String BInstr
  | .localGet x => return .localGet (← position locals x)
  | .const (.i32 s) => return .const (.i32 (← intBits 32 s).toUInt32)
  | .const (.i64 s) => return .const (.i64 (← intBits 64 s).toUInt64)
  | .const (.f32 s) => return .const (.f32 (← floatBits .f32 s).toUInt32)
  | .const (.f64 s) => return .const (.f64 (← floatBits .f64 s).toUInt64)
  | .vecConst v => return .vecConst (← v128Bytes v)
  | .vecShuffle v => return .vecShuffle (← shuffleBytes v)
  | .vecUnOp op => return .vecUnOp op
  | .vecBinOp op => return .vecBinOp op
  | .vecTernOp op => return .vecTernOp op
  | .vecShift op => return .vecShift op
  | .vecTest op => return .vecTest op
  | .vecBitmask s => return .vecBitmask s
  | .vecSplat s => return .vecSplat s
  | .vecExtract s sg k => return .vecExtract s sg k
  | .vecReplace s k => return .vecReplace s k
  | .vecBitselect => return .vecBitselect
  | _ => .error "resolve: instruction outside these tests"

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

def lowerFn (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : Except String (List TInstr) :=
  match Elab.run {} (elabFuncT params results body) with
  | .error d => .error ("elab error: " ++ d.message)
  | .ok (typed, store) =>
    let st0 : LState := params.foldl (fun s (n, _) =>
      let (w, ns) := s.ns.add n; { s with ns, locals := (n, w) :: s.locals }) {}
    match ((typed.mapM lowerT).run ⟨store, {}⟩).run st0 with
    | .ok (code, _) => .ok code.flatten
    | .error m => .error ("lower error: " ++ m)

/-- Elaborate, lower, resolve and encode one function body (no locals). -/
def compile (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : String :=
  match lowerFn params results body with
  | .error m => m
  | .ok code =>
    match code.mapM (resolve (params.map (·.1))) with
    | .error m => "resolve error: " ++ m
    | .ok bs => match Binary.run (Binary.instrs bs) with
      | .ok o => hex o.bytes.toList
      | .error m => "encode error: " ++ m

def rejected (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : Bool :=
  (compile params results body).startsWith "elab error"

/-! ## Every op -/

/-- The reference compiler's bytes for each function of `ops.wax` (without its `f_`). -/
def opsGolden : List (String × String) := [
  ("neg_i8x16", "2000fd61"),
  ("neg_i16x8", "2000fd8101"),
  ("neg_i32x4", "2000fda101"),
  ("neg_i64x2", "2000fdc101"),
  ("neg_f32x4", "2000fde101"),
  ("neg_f64x2", "2000fded01"),
  ("abs_i8x16", "2000fd60"),
  ("abs_i16x8", "2000fd8001"),
  ("abs_i32x4", "2000fda001"),
  ("abs_i64x2", "2000fdc001"),
  ("abs_f32x4", "2000fde001"),
  ("abs_f64x2", "2000fdec01"),
  ("sqrt_f32x4", "2000fde301"),
  ("sqrt_f64x2", "2000fdef01"),
  ("not_v128", "2000fd4d"),
  ("popcnt_i8x16", "2000fd62"),
  ("promote_low_f32x4_f64x2", "2000fd5f"),
  ("demote_f64x2_zero_f32x4", "2000fd5e"),
  ("trunc_sat_f32x4_s_i32x4", "2000fdf801"),
  ("trunc_sat_f32x4_u_i32x4", "2000fdf901"),
  ("trunc_sat_f64x2_s_i32x4", "2000fdfc01"),
  ("trunc_sat_f64x2_u_i32x4", "2000fdfd01"),
  ("convert_i32x4_s_f32x4", "2000fdfa01"),
  ("convert_i32x4_u_f32x4", "2000fdfb01"),
  ("convert_low_i32x4_s_f64x2", "2000fdfe01"),
  ("convert_low_i32x4_u_f64x2", "2000fdff01"),
  ("extend_low_i8x16_s_i16x8", "2000fd8701"),
  ("extend_low_i8x16_u_i16x8", "2000fd8901"),
  ("extend_low_i16x8_s_i32x4", "2000fda701"),
  ("extend_low_i16x8_u_i32x4", "2000fda901"),
  ("extend_low_i32x4_s_i64x2", "2000fdc701"),
  ("extend_low_i32x4_u_i64x2", "2000fdc901"),
  ("extend_high_i8x16_s_i16x8", "2000fd8801"),
  ("extend_high_i8x16_u_i16x8", "2000fd8a01"),
  ("extend_high_i16x8_s_i32x4", "2000fda801"),
  ("extend_high_i16x8_u_i32x4", "2000fdaa01"),
  ("extend_high_i32x4_s_i64x2", "2000fdc801"),
  ("extend_high_i32x4_u_i64x2", "2000fdca01"),
  ("ceil_f32x4", "2000fd67"),
  ("ceil_f64x2", "2000fd74"),
  ("floor_f32x4", "2000fd68"),
  ("floor_f64x2", "2000fd75"),
  ("trunc_f32x4", "2000fd69"),
  ("trunc_f64x2", "2000fd7a"),
  ("nearest_f32x4", "2000fd6a"),
  ("nearest_f64x2", "2000fd9401"),
  ("extadd_pairwise_i8x16_s_i16x8", "2000fd7c"),
  ("extadd_pairwise_i8x16_u_i16x8", "2000fd7d"),
  ("extadd_pairwise_i16x8_s_i32x4", "2000fd7e"),
  ("extadd_pairwise_i16x8_u_i32x4", "2000fd7f"),
  ("relaxed_trunc_f32x4_s_i32x4", "2000fd8102"),
  ("relaxed_trunc_f32x4_u_i32x4", "2000fd8202"),
  ("relaxed_trunc_f64x2_s_zero_i32x4", "2000fd8302"),
  ("relaxed_trunc_f64x2_u_zero_i32x4", "2000fd8402"),
  ("add_i8x16", "20002001fd6e"),
  ("add_i16x8", "20002001fd8e01"),
  ("add_i32x4", "20002001fdae01"),
  ("add_i64x2", "20002001fdce01"),
  ("add_f32x4", "20002001fde401"),
  ("add_f64x2", "20002001fdf001"),
  ("sub_i8x16", "20002001fd71"),
  ("sub_i16x8", "20002001fd9101"),
  ("sub_i32x4", "20002001fdb101"),
  ("sub_i64x2", "20002001fdd101"),
  ("sub_f32x4", "20002001fde501"),
  ("sub_f64x2", "20002001fdf101"),
  ("mul_i16x8", "20002001fd9501"),
  ("mul_i32x4", "20002001fdb501"),
  ("mul_i64x2", "20002001fdd501"),
  ("mul_f32x4", "20002001fde601"),
  ("mul_f64x2", "20002001fdf201"),
  ("div_f32x4", "20002001fde701"),
  ("div_f64x2", "20002001fdf301"),
  ("min_s_i8x16", "20002001fd76"),
  ("min_s_i16x8", "20002001fd9601"),
  ("min_s_i32x4", "20002001fdb601"),
  ("min_u_i8x16", "20002001fd77"),
  ("min_u_i16x8", "20002001fd9701"),
  ("min_u_i32x4", "20002001fdb701"),
  ("min_f32x4", "20002001fde801"),
  ("min_f64x2", "20002001fdf401"),
  ("max_s_i8x16", "20002001fd78"),
  ("max_s_i16x8", "20002001fd9801"),
  ("max_s_i32x4", "20002001fdb801"),
  ("max_u_i8x16", "20002001fd79"),
  ("max_u_i16x8", "20002001fd9901"),
  ("max_u_i32x4", "20002001fdb901"),
  ("max_f32x4", "20002001fde901"),
  ("max_f64x2", "20002001fdf501"),
  ("pmin_f32x4", "20002001fdea01"),
  ("pmin_f64x2", "20002001fdf601"),
  ("pmax_f32x4", "20002001fdeb01"),
  ("pmax_f64x2", "20002001fdf701"),
  ("avgr_u_i8x16", "20002001fd7b"),
  ("avgr_u_i16x8", "20002001fd9b01"),
  ("q15mulr_sat_s_i16x8", "20002001fd8201"),
  ("dot_i16x8_s_i32x4", "20002001fdba01"),
  ("add_sat_s_i8x16", "20002001fd6f"),
  ("add_sat_s_i16x8", "20002001fd8f01"),
  ("add_sat_u_i8x16", "20002001fd70"),
  ("add_sat_u_i16x8", "20002001fd9001"),
  ("sub_sat_s_i8x16", "20002001fd72"),
  ("sub_sat_s_i16x8", "20002001fd9201"),
  ("sub_sat_u_i8x16", "20002001fd73"),
  ("sub_sat_u_i16x8", "20002001fd9301"),
  ("eq_i8x16", "20002001fd23"),
  ("eq_i16x8", "20002001fd2d"),
  ("eq_i32x4", "20002001fd37"),
  ("eq_i64x2", "20002001fdd601"),
  ("eq_f32x4", "20002001fd41"),
  ("eq_f64x2", "20002001fd47"),
  ("ne_i8x16", "20002001fd24"),
  ("ne_i16x8", "20002001fd2e"),
  ("ne_i32x4", "20002001fd38"),
  ("ne_i64x2", "20002001fdd701"),
  ("ne_f32x4", "20002001fd42"),
  ("ne_f64x2", "20002001fd48"),
  ("lt_s_i8x16", "20002001fd25"),
  ("lt_s_i16x8", "20002001fd2f"),
  ("lt_s_i32x4", "20002001fd39"),
  ("lt_s_i64x2", "20002001fdd801"),
  ("lt_u_i8x16", "20002001fd26"),
  ("lt_u_i16x8", "20002001fd30"),
  ("lt_u_i32x4", "20002001fd3a"),
  ("lt_f32x4", "20002001fd43"),
  ("lt_f64x2", "20002001fd49"),
  ("gt_s_i8x16", "20002001fd27"),
  ("gt_s_i16x8", "20002001fd31"),
  ("gt_s_i32x4", "20002001fd3b"),
  ("gt_s_i64x2", "20002001fdd901"),
  ("gt_u_i8x16", "20002001fd28"),
  ("gt_u_i16x8", "20002001fd32"),
  ("gt_u_i32x4", "20002001fd3c"),
  ("gt_f32x4", "20002001fd44"),
  ("gt_f64x2", "20002001fd4a"),
  ("le_s_i8x16", "20002001fd29"),
  ("le_s_i16x8", "20002001fd33"),
  ("le_s_i32x4", "20002001fd3d"),
  ("le_s_i64x2", "20002001fdda01"),
  ("le_u_i8x16", "20002001fd2a"),
  ("le_u_i16x8", "20002001fd34"),
  ("le_u_i32x4", "20002001fd3e"),
  ("le_f32x4", "20002001fd45"),
  ("le_f64x2", "20002001fd4b"),
  ("ge_s_i8x16", "20002001fd2b"),
  ("ge_s_i16x8", "20002001fd35"),
  ("ge_s_i32x4", "20002001fd3f"),
  ("ge_s_i64x2", "20002001fddb01"),
  ("ge_u_i8x16", "20002001fd2c"),
  ("ge_u_i16x8", "20002001fd36"),
  ("ge_u_i32x4", "20002001fd40"),
  ("ge_f32x4", "20002001fd46"),
  ("ge_f64x2", "20002001fd4c"),
  ("and_v128", "20002001fd4e"),
  ("or_v128", "20002001fd50"),
  ("xor_v128", "20002001fd51"),
  ("andnot_v128", "20002001fd4f"),
  ("swizzle_i8x16", "20002001fd0e"),
  ("relaxed_swizzle_i8x16", "20002001fd8002"),
  ("narrow_i16x8_s_i8x16", "20002001fd65"),
  ("narrow_i32x4_s_i16x8", "20002001fd8501"),
  ("narrow_i16x8_u_i8x16", "20002001fd66"),
  ("narrow_i32x4_u_i16x8", "20002001fd8601"),
  ("extmul_low_i8x16_s_i16x8", "20002001fd9c01"),
  ("extmul_low_i16x8_s_i32x4", "20002001fdbc01"),
  ("extmul_low_i32x4_s_i64x2", "20002001fddc01"),
  ("extmul_low_i8x16_u_i16x8", "20002001fd9e01"),
  ("extmul_low_i16x8_u_i32x4", "20002001fdbe01"),
  ("extmul_low_i32x4_u_i64x2", "20002001fdde01"),
  ("extmul_high_i8x16_s_i16x8", "20002001fd9d01"),
  ("extmul_high_i16x8_s_i32x4", "20002001fdbd01"),
  ("extmul_high_i32x4_s_i64x2", "20002001fddd01"),
  ("extmul_high_i8x16_u_i16x8", "20002001fd9f01"),
  ("extmul_high_i16x8_u_i32x4", "20002001fdbf01"),
  ("extmul_high_i32x4_u_i64x2", "20002001fddf01"),
  ("relaxed_min_f32x4", "20002001fd8d02"),
  ("relaxed_min_f64x2", "20002001fd8f02"),
  ("relaxed_max_f32x4", "20002001fd8e02"),
  ("relaxed_max_f64x2", "20002001fd9002"),
  ("relaxed_q15mulr_s_i16x8", "20002001fd9102"),
  ("relaxed_dot_i8x16_i7x16_s_i16x8", "20002001fd9202"),
  ("relaxed_madd_f32x4", "200020012002fd8502"),
  ("relaxed_madd_f64x2", "200020012002fd8702"),
  ("relaxed_nmadd_f32x4", "200020012002fd8602"),
  ("relaxed_nmadd_f64x2", "200020012002fd8802"),
  ("relaxed_laneselect_i8x16", "200020012002fd8902"),
  ("relaxed_laneselect_i16x8", "200020012002fd8a02"),
  ("relaxed_laneselect_i32x4", "200020012002fd8b02"),
  ("relaxed_laneselect_i64x2", "200020012002fd8c02"),
  ("relaxed_dot_i8x16_i7x16_add_s_i32x4", "200020012002fd9302"),
  ("shl_i8x16", "20002001fd6b"),
  ("shl_i16x8", "20002001fd8b01"),
  ("shl_i32x4", "20002001fdab01"),
  ("shl_i64x2", "20002001fdcb01"),
  ("shr_s_i8x16", "20002001fd6c"),
  ("shr_s_i16x8", "20002001fd8c01"),
  ("shr_s_i32x4", "20002001fdac01"),
  ("shr_s_i64x2", "20002001fdcc01"),
  ("shr_u_i8x16", "20002001fd6d"),
  ("shr_u_i16x8", "20002001fd8d01"),
  ("shr_u_i32x4", "20002001fdad01"),
  ("shr_u_i64x2", "20002001fdcd01"),
  ("any_true_v128", "2000fd53"),
  ("all_true_i8x16", "2000fd63"),
  ("all_true_i16x8", "2000fd8301"),
  ("all_true_i32x4", "2000fda301"),
  ("all_true_i64x2", "2000fdc301"),
  ("bitmask_i8x16", "2000fd64"),
  ("bitmask_i16x8", "2000fd8401"),
  ("bitmask_i32x4", "2000fda401"),
  ("bitmask_i64x2", "2000fdc401"),
  ("splat_i8x16", "2000fd0f"),
  ("splat_i16x8", "2000fd10"),
  ("splat_i32x4", "2000fd11"),
  ("splat_i64x2", "2000fd12"),
  ("splat_f32x4", "2000fd13"),
  ("splat_f64x2", "2000fd14"),
  ("extract_lane_s_i8x16", "2000fd150f"),
  ("extract_lane_u_i8x16", "2000fd160f"),
  ("extract_lane_s_i16x8", "2000fd1807"),
  ("extract_lane_u_i16x8", "2000fd1907"),
  ("extract_lane_i32x4", "2000fd1b03"),
  ("extract_lane_i64x2", "2000fd1d01"),
  ("extract_lane_f32x4", "2000fd1f03"),
  ("extract_lane_f64x2", "2000fd2101"),
  ("replace_lane_i8x16", "20002001fd170f"),
  ("replace_lane_i16x8", "20002001fd1a07"),
  ("replace_lane_i32x4", "20002001fd1c03"),
  ("replace_lane_i64x2", "20002001fd1e01"),
  ("replace_lane_f32x4", "20002001fd2003"),
  ("replace_lane_f64x2", "20002001fd2201"),
  ("shuffle_i8x16", "20002001fd0d001102130415061708190a1b0c1d0e1f")
]

def tyVal : Simd.Ty → ValType
  | .v128 => .v128 | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

def shuffleLanes : List Nat := [0, 17, 2, 19, 4, 21, 6, 23, 8, 25, 10, 27, 12, 29, 14, 31]

/-- The function `ops.wax` has for an op, rebuilt from the table. -/
def opFn (k : Simd.Kind) : String :=
  let params := k.operands.zipIdx.map fun (t, j) => (s!"p{j}", tyVal t)
  let imms := match k.imm with
    | .none => [] | .lane s => [toString (Simd.laneCount s - 1)] | .shuffle => shuffleLanes.map toString
  let args := imms.map int ++ (params.drop 1).map (get ·.1)
  compile params [tyVal k.result] [call (get "p0") k.name args]

/-- The ops whose bytes differ from the reference, or that have no reference entry. -/
def opMismatches : List String :=
  (Simd.Kind.all.filter (·.exists_)).filterMap fun k =>
    match opsGolden.lookup k.name with
    | some h => if opFn k == h then none else some s!"{k.name}: {opFn k} ≠ {h}"
    | none => some s!"{k.name}: no reference entry"

#guard opMismatches == []
#guard opsGolden.length == 232 && (Simd.Kind.all.filter (·.exists_)).length == 232
#guard Simd.Kind.all.length == 234
-- The two names upstream registers without an instruction are rejected here.
#guard (Simd.Kind.all.filter (!·.exists_)).map (·.name) ==
  ["relaxed_laneselect_f32x4", "relaxed_laneselect_f64x2"]
#guard (Simd.Kind.all.filter (!·.exists_)).all fun k => (opFn k).startsWith "elab error"

/-! ## Completeness against the target encoder

Every value of the target's vector-op types (including combinations that do not exist,
such as `i8x16.mul` or `f32x4.all_true`) is enumerated. The ones the encoder gives an
opcode are exactly the table's ops that exist; `Thms.encodable` is the converse
direction, proved. -/

def shapesC : List VecShape := [.i8x16, .i16x8, .i32x4, .i64x2, .f32x4, .f64x2]
def fsC : List FloatKind := [.f32, .f64]
def sgC : List Target.Signage := [.signed, .unsigned]
def osgC : List (Option Target.Signage) := [none, some .signed, some .unsigned]
def smC : List SmallInt := [.i8, .i16]
def nwC : List NarrowWidth := [.w8, .w16, .w32]

def unC : List VecUnOp :=
  shapesC.map .neg ++ shapesC.map .abs ++ fsC.map .sqrt ++ fsC.map .ceil ++ fsC.map .floor ++
  fsC.map .trunc ++ fsC.map .nearest ++ [.not, .promote, .demote, .popcnt] ++
  fsC.flatMap (fun f => sgC.map (.truncSat f)) ++ fsC.flatMap (fun f => sgC.map (.convert f)) ++
  [Half.low, .high].flatMap (fun h => nwC.flatMap fun w => sgC.map (.extend h w)) ++
  sgC.flatMap (fun s => smC.map (.extAddPairwise s)) ++ sgC.map .relaxedTrunc ++
  sgC.map .relaxedTruncZero
def binC : List VecBinOp :=
  shapesC.flatMap (fun s => [.add s, .sub s, .mul s, .eq s, .ne s, .relaxedMin s, .relaxedMax s]) ++
  fsC.flatMap (fun f => [.div f, .pmin f, .pmax f]) ++
  osgC.flatMap (fun g => shapesC.flatMap fun s => [.min g s, .max g s, .lt g s, .gt g s, .le g s, .ge g s]) ++
  smC.map .avgr ++ sgC.flatMap (fun g => smC.flatMap fun w => [.addSat g w, .subSat g w, .narrow g w]) ++
  sgC.flatMap (fun g => nwC.flatMap fun w => [.extMulLow g w, .extMulHigh g w]) ++
  [.q15MulrSat, .dot, .and, .or, .xor, .andNot, .swizzle, .relaxedSwizzle, .relaxedQ15Mulr, .relaxedDot]
def ternC : List VecTernOp :=
  fsC.flatMap (fun f => [.relaxedMAdd f, .relaxedNMAdd f]) ++ shapesC.map .relaxedLaneSelect ++
  [.relaxedDotAdd]
def candidates : List Simd.Kind :=
  unC.map .un ++ binC.map .bin ++ ternC.map .tern ++
  shapesC.map (.shift ∘ .shl) ++ sgC.flatMap (fun g => shapesC.map (.shift ∘ .shr g)) ++
  [.test .anyTrue] ++ shapesC.map (.test ∘ .allTrue) ++ shapesC.map .bitmask ++
  shapesC.map .splat ++ osgC.flatMap (fun g => shapesC.map (.extract · g)) ++
  shapesC.map .replace ++ [.shuffle]

def encodes : Simd.Kind → Bool
  | .un op => (Binary.vecUnOpCode op).isSome
  | .bin op => (Binary.vecBinOpCode op).isSome
  | .tern op => (Binary.vecTernOpCode op).isSome
  | .shift op => (Binary.vecShiftCode op).isSome
  | .test op => (Binary.vecTestCode op).isSome
  | .bitmask s => (Binary.vecBitmaskCode s).isSome
  | .extract s sg => (Binary.vecExtractCode s sg).isSome
  | .splat _ | .replace _ | .shuffle => true

#guard (candidates.filter encodes).all fun k => Simd.Kind.all.contains k && k.exists_
#guard (Simd.Kind.all.filter (·.exists_)).all candidates.contains
#guard (candidates.filter encodes).length == 232

/-! ## Constants, literal operands and immediates (`extra.wax`) -/

def zeros (n : Nat) : List (Instr Loc) := List.replicate n (int "0")
def v : String × ValType := ("v", .v128)

#guard compile [] [.v128] [v128 "i8x16" ([int "255", neg (int "128"), int "0x7f", int "1_0"] ++
    (List.range 12).map (int ∘ toString))] == "fd0cff807f0a000102030405060708090a0b"
#guard compile [] [.v128] [v128 "i16x8" [int "65535", neg (int "32768"), int "0", int "1", int "2",
    int "3", int "4", int "0xffff"]] == "fd0cffff008000000100020003000400ffff"
#guard compile [] [.v128] [v128 "i32x4" [int "4294967295", neg (int "2147483648"), int "0x10",
    int "7"]] == "fd0cffffffff000000801000000007000000"
#guard compile [] [.v128] [v128 "i64x2" [int "18446744073709551615", neg (int "9223372036854775808")]] ==
  "fd0cffffffffffffffff0000000000000080"
#guard compile [] [.v128] [v128 "f32x4" [flt "inf", neg (flt "nan"), int "1", neg (flt "0.5")]] ==
  "fd0c0000807f0000c0ff0000803f000000bf"
#guard compile [] [.v128] [v128 "f64x2" [flt "0x1p-3", flt "nan:0x4"]] ==
  "fd0c000000000000c03f040000000000f07f"
#guard compile [("a", .v128), ("b", .v128), ("c", .v128)] [.v128]
  [v128 "bitselect" [get "a", get "b", get "c"]] == "200020012002fd52"
#guard compile [v] [.v128] [call (get "v") "shl_i64x2" [int "3"]] == "20004103fdcb01"
#guard compile [("x", .f32)] [.v128] [call (get "x") "splat_f32x4" []] == "2000fd13"
#guard compile [] [.v128] [call (flt "1.5") "splat_f64x2" []] == "44000000000000f83ffd14"
#guard compile [v] [.v128] [call (get "v") "replace_lane_i64x2" [int "0", int "5000000000"]] ==
  "20004280e497d012fd1e00"
#guard compile [v] [.v128] [call (get "v") "replace_lane_f64x2" [int "1", flt "2.5"]] ==
  "2000440000000000000440fd2201"
#guard compile [v] [.i64] [call (get "v") "extract_lane_i64x2" [int "0x1"]] == "2000fd1d01"
#guard compile [("a", .v128), ("b", .v128)] [.v128] [call (get "a") "shuffle_i8x16"
    ([0, 17, 2].map (int ∘ toString) ++ [int "0x13"] ++
     [4, 21, 6, 23, 8, 25, 10, 27, 12, 29, 14].map (int ∘ toString) ++ [int "3_1", get "b"])] ==
  "20002001fd0d001102130415061708190a1b0c1d0e1f"
#guard compile [v] [.i32] [call (call (get "v") "add_i32x4" [get "v"]) "extract_lane_i32x4" [int "3"]] ==
  "20002000fdae01fd1b03"
#guard compile [v] [.v128] [call (v128 "i32x4" [int "1", int "2", int "3", int "4"]) "add_i32x4" [get "v"]] ==
  "fd0c010000000200000003000000040000002000fdae01"
#guard compile [v] [.i32] [call (get "v") "any_true_v128" []] == "2000fd53"

/-! ## Immediates in the text output

Constant lanes keep their literal text (upstream's `literal_string`); lane indices are
values, and the shuffle indices are printed in decimal, as upstream prints them. -/

#guard match lowerFn [] [.v128] [v128 "i8x16" ([int "255", neg (int "128"), int "0x7f", int "1_0"] ++ zeros 12)] with
  | .ok [.vecConst ⟨.i8x16, "255" :: "-128" :: "0x7f" :: "1_0" :: _⟩] => true
  | _ => false
#guard match lowerFn [] [.v128] [v128 "f32x4" [flt "inf", neg (flt "nan"), int "1", neg (flt "0.5")]] with
  | .ok [.vecConst ⟨.f32x4, ["inf", "-nan", "1", "-0.5"]⟩] => true
  | _ => false
#guard match lowerFn [v] [.i64] [call (get "v") "extract_lane_i64x2" [int "0x1"]] with
  | .ok [.localGet _, .vecExtract .i64x2 none 1] => true
  | _ => false
#guard match lowerFn [("a", .v128), ("b", .v128)] [.v128] [call (get "a") "shuffle_i8x16"
    ((List.range 15).map (int ∘ toString) ++ [int "0x1f", get "b"])] with
  | .ok [_, _, .vecShuffle ⟨.i8x16, ls⟩] => ls == (List.range 15).map toString ++ ["31"]
  | _ => false

/-! ## Rejections

Each body is also rejected by the reference compiler (`tests/wax-full/simd/reject/`,
checked by `tests/wax-full/simd/check.sh`). -/

-- Lane immediates: out of range, not a literal, negative, missing; operand counts.
#guard rejected [v] [.i32] [call (get "v") "extract_lane_s_i8x16" [int "16"]]
#guard rejected [("a", .v128), ("b", .v128)] [.v128] [call (get "a") "shuffle_i8x16"
    ((32 :: (List.range 15)).map (int ∘ toString) ++ [get "b"])]
#guard rejected [v, ("k", .i32)] [.i32] [call (get "v") "extract_lane_i32x4" [get "k"]]
#guard rejected [v] [.i32] [call (get "v") "extract_lane_i32x4" [neg (int "1")]]
#guard rejected [v] [.i32] [call (get "v") "extract_lane_i32x4" []]
#guard rejected [v] [.v128] [call (get "v") "neg_i32x4" [get "v"]]
#guard rejected [("a", .v128), ("b", .v128)] [.v128] [call (get "a") "shuffle_i8x16"
    [int "0", int "1", int "2", get "b"]]
-- Constants: lane range, a float in an integer lane, a non-literal, arity.
#guard rejected [] [.v128] [v128 "i8x16" (int "256" :: zeros 15)]
#guard rejected [] [.v128] [v128 "i8x16" (neg (int "129") :: zeros 15)]
#guard rejected [] [.v128] [v128 "i64x2" [neg (int "9223372036854775809"), int "0"]]
#guard rejected [] [.v128] [v128 "i64x2" [int "18446744073709551616", int "0"]]
#guard rejected [] [.v128] [v128 "i32x4" (flt "1.5" :: zeros 3)]
#guard rejected [("x", .i32)] [.v128] [v128 "i32x4" (get "x" :: zeros 3)]
#guard rejected [] [.v128] [v128 "i32x4" (zeros 3)]
#guard rejected [("a", .v128)] [.v128] [v128 "bitselect" [get "a", get "a"]]
#guard rejected [("a", .v128), ("x", .i32)] [.v128] [v128 "bitselect" [get "a", get "a", get "x"]]
#guard compile [] [.v128] [v128 "foo" []] == "elab error: There is no 'v128::foo' intrinsic."
-- Operand and result types.
#guard rejected [("x", .i32), v] [.v128] [call (get "x") "add_i32x4" [get "v"]]
#guard rejected [v] [.v128] [call (get "v") "add_i32x4" [int "1"]]
#guard rejected [v, ("n", .i64)] [.v128] [call (get "v") "shl_i32x4" [get "n"]]
#guard rejected [v] [.v128] [call (get "v") "replace_lane_i32x4" [int "0", flt "1.5"]]
#guard rejected [("x", .i64)] [.v128] [call (get "x") "splat_i32x4" []]
#guard rejected [v] [.i64] [call (get "v") "bitmask_i8x16" []]
-- A hint on a vector instruction (`check_hints`).
#guard compile [v] [.v128] [.mk (.call (e (.structGet (get "v") (id "neg_i32x4"))) []) l
    { freq := some ⟨1, l⟩ }] ==
  "lower error: An instruction-frequency hint may only prefix a call or a control instruction."

/-! ## Lane order in the shared dispatcher

The SIMD lane registered **after** the integrator's lanes (control, numeric methods, the
interim direct calls). The numeric methods' names are disjoint from the vector ops
(`Thms.names_disjoint`), so the order does not matter yet. It will once the
calls lane of #7746 (which takes every method call nobody claimed) is registered: the SIMD
lane must then come before it. -/

def elabLate (params : List (String × ValType)) (body : Instr Loc) : String :=
  match Elab.run {} (do
      for (n, t) in params do bindLocal n (← fresh (.valtype ⟨t, none⟩)) l
      Elab.elabWith { lanes := Elab.lanes ++ [Elab.Simd.lane] } body) with
  | .ok _ => "ok"
  | .error d => d.message

#guard elabLate [v] (call (get "v") "add_i32x4" [get "v"]) == "ok"
#guard elabLate [] (v128 "i32x4" [int "1", int "2", int "3", int "4"]) == "ok"
-- A scalar numeric method is still the numeric lane's (`Elab.Methods`), in either order.
#guard elabLate [("x", .f32)] (call (get "x") "sqrt" []) == "ok"
#guard elabLate [] (v128 "foo" []) == "There is no 'v128::foo' intrinsic."

/-! ## Declining

A method on a reference receiver is a call through a struct field (`method_is_struct_field`),
the gc and calls lanes' form: the lane returns `none` and leaves the state as it was. A
call the lane does not own (an unknown method, another namespace) is declined too. -/

def declines (params : List (String × ValType)) (i : Instr Loc) : Bool :=
  match Elab.run {} (do
      for (n, t) in params do bindLocal n (← fresh (.valtype ⟨t, none⟩)) l
      let before := (← getThe State).store.nodes.size
      let r ← Simd.elab? elabT i
      return (r.isNone, (← getThe State).store.nodes.size == before)) with
  | .ok ((true, true), _) => true
  | _ => false

#guard declines [("s", .ref ⟨true, .any⟩), v] (call (get "s") "add_i32x4" [get "v"])
#guard declines [v] (call (get "v") "rotl" [int "1"])
#guard declines [] (e (.call (e (.path (id "i64") (id "add128"))) []))
#guard !declines [v] (call (get "v") "neg_i32x4" [])

end

end Silmaril.Wasm.Wax.Full.Lower.SimdTests
