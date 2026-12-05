module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs

@[expose] public section

/-! # Wax full lowering: WAT mnemonic tables

The instruction spellings of the WAT renderer, transcribed from `src/lib-wasm/output.ml`
(`int_un_op`, `int_bin_op`, `float_un_op`, `float_bin_op`, the load/store and vector
cases of `instr_unhinted`) and `src/lib-wasm/simd.ml` (`wat_mnemonic`, `wat_un_op`,
`wat_bin_op` and their shapes) of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047),
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`. Atomic mnemonics are
`Target.Atomics.name`.

The shared syntax can represent operators that do not exist (`i32.extend32_s`,
`f32x4.all_true`, `i8x16.mul`, …). Upstream prints some of them and crashes on others
(`Option.get`, `assert false`). Here every table is partial, and its domain is exactly
the domain of the binary encoder's opcode table for the same family: a mnemonic is
`some` if and only if `Binary.Encode` has an opcode for the operator. The renderer
reports the others as errors, as the encoder does.

The natural alignments (`num_type_nat_align`, `storage_type_nat_align`,
`vec_load_op_nat_align`, `vec_lane_op_nat_align`, `Atomics.natural_align_log2`) decide
when `align=` is printed: only when the alignment differs from the natural one.
-/

namespace Silmaril.Wasm.Wax.Full.Wat

open Target

def signage (op : String) : Signage → String
  | .signed => op ++ "_s"
  | .unsigned => op ++ "_u"

def floatKind : FloatKind → String | .f32 => "f32" | .f64 => "f64"
def intKind : IntKind → String | .i32 => "i32" | .i64 => "i64"

def numType : NumType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64"

def narrowBits : NarrowWidth → String | .w8 => "8" | .w16 => "16" | .w32 => "32"

def laneBits : LaneWidth → String | .i8 => "8" | .i16 => "16" | .i32 => "32" | .i64 => "64"

def shape : VecShape → String
  | .i8x16 => "i8x16" | .i16x8 => "i16x8" | .i32x4 => "i32x4"
  | .i64x2 => "i64x2" | .f32x4 => "f32x4" | .f64x2 => "f64x2"

def floatShape : FloatKind → String | .f32 => "f32x4" | .f64 => "f64x2"

/-- The input shape named by a widening operator's narrow width. -/
def narrowShape : NarrowWidth → String | .w8 => "i8x16" | .w16 => "i16x8" | .w32 => "i32x4"

/-- The result shape of a widening operator. -/
def wideShape : NarrowWidth → String | .w8 => "i16x8" | .w16 => "i32x4" | .w32 => "i64x2"

def smallShape : SmallInt → String | .i8 => "i8x16" | .i16 => "i16x8"
def smallWideShape : SmallInt → String | .i8 => "i16x8" | .i16 => "i32x4"

/-- Keep a mnemonic only where the encoder has an opcode. -/
def gate {α : Type} (code : Option α) (s : String) : Option String := code.map fun _ => s

/-! ## Scalar operators -/

def intUnOp (width : String) : IntUnOp → String
  | .clz => "clz" | .ctz => "ctz" | .popcnt => "popcnt" | .eqz => "eqz"
  | .trunc f s => signage ("trunc_" ++ floatKind f) s
  | .truncSat f s => signage ("trunc_sat_" ++ floatKind f) s
  | .reinterpret => "reinterpret_f" ++ width
  | .extendS w => "extend" ++ narrowBits w ++ "_s"

def intBinOp : IntBinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul"
  | .div s => signage "div" s | .rem s => signage "rem" s
  | .and => "and" | .or => "or" | .xor => "xor" | .shl => "shl"
  | .shr s => signage "shr" s
  | .rotl => "rotl" | .rotr => "rotr" | .eq => "eq" | .ne => "ne"
  | .lt s => signage "lt" s | .gt s => signage "gt" s
  | .le s => signage "le" s | .ge s => signage "ge" s

def floatUnOp (width : String) : FloatUnOp → String
  | .neg => "neg" | .abs => "abs" | .ceil => "ceil" | .floor => "floor"
  | .trunc => "trunc" | .nearest => "nearest" | .sqrt => "sqrt"
  | .convert i s => signage ("convert_" ++ intKind i) s
  | .reinterpret => "reinterpret_i" ++ width

def floatBinOp : FloatBinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"
  | .min => "min" | .max => "max" | .copySign => "copysign"
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .gt => "gt" | .le => "le" | .ge => "ge"

/-- A scalar unary operator; `none` where the encoder has no opcode. -/
def unOp (op : NumOp IntUnOp FloatUnOp) : Option String :=
  gate (Binary.unOpCode op) <| match op with
    | .i32 o => "i32." ++ intUnOp "32" o
    | .i64 o => "i64." ++ intUnOp "64" o
    | .f32 o => "f32." ++ floatUnOp "32" o
    | .f64 o => "f64." ++ floatUnOp "64" o

/-- A scalar binary operator (every one exists). -/
def binOp : NumOp IntBinOp FloatBinOp → String
  | .i32 o => "i32." ++ intBinOp o
  | .i64 o => "i64." ++ intBinOp o
  | .f32 o => "f32." ++ floatBinOp o
  | .f64 o => "f64." ++ floatBinOp o

/-! ## Vector operators (`simd.ml`) -/

def vecUnOpName : VecUnOp → String
  | .neg _ => "neg" | .abs _ => "abs" | .sqrt _ => "sqrt" | .not => "not"
  | .truncSat .f32 s => signage "trunc_sat_f32x4" s
  | .truncSat .f64 s => signage "trunc_sat_f64x2" s ++ "_zero"
  | .convert .f32 s => signage "convert_i32x4" s
  | .convert .f64 s => signage "convert_low_i32x4" s
  | .extend h w s =>
    signage ("extend_" ++ (match h with | .low => "low" | .high => "high") ++ "_" ++
      narrowShape w) s
  | .promote => "promote_low_f32x4" | .demote => "demote_f64x2_zero"
  | .ceil _ => "ceil" | .floor _ => "floor" | .trunc _ => "trunc" | .nearest _ => "nearest"
  | .popcnt => "popcnt"
  | .extAddPairwise s w => signage ("extadd_pairwise_" ++ smallShape w) s
  | .relaxedTrunc s => signage "relaxed_trunc_f32x4" s
  | .relaxedTruncZero s => signage "relaxed_trunc_f64x2" s ++ "_zero"

def vecUnOpShape : VecUnOp → String
  | .neg s | .abs s => shape s
  | .popcnt => "i8x16" | .not => "v128"
  | .truncSat _ _ => "i32x4"
  | .ceil f | .floor f | .trunc f | .nearest f | .sqrt f | .convert f _ => floatShape f
  | .extend _ w _ => wideShape w
  | .promote => "f64x2" | .demote => "f32x4"
  | .extAddPairwise _ w => smallWideShape w
  | .relaxedTrunc _ | .relaxedTruncZero _ => "i32x4"

def optSignage (op : String) : Option Signage → String
  | none => op
  | some s => signage op s

def vecBinOpName : VecBinOp → String
  | .add _ => "add" | .sub _ => "sub" | .mul _ => "mul" | .div _ => "div"
  | .min sg _ => optSignage "min" sg | .max sg _ => optSignage "max" sg
  | .pmin _ => "pmin" | .pmax _ => "pmax"
  | .avgr _ => "avgr_u" | .q15MulrSat => "q15mulr_sat_s"
  | .addSat sg _ => signage "add_sat" sg | .subSat sg _ => signage "sub_sat" sg
  | .dot => "dot_i16x8_s"
  | .eq _ => "eq" | .ne _ => "ne"
  | .lt sg _ => optSignage "lt" sg | .gt sg _ => optSignage "gt" sg
  | .le sg _ => optSignage "le" sg | .ge sg _ => optSignage "ge" sg
  | .and => "and" | .or => "or" | .xor => "xor" | .andNot => "andnot"
  | .narrow sg w => signage ("narrow_" ++ smallWideShape w) sg
  | .swizzle => "swizzle"
  | .extMulLow sg w => signage ("extmul_low_" ++ narrowShape w) sg
  | .extMulHigh sg w => signage ("extmul_high_" ++ narrowShape w) sg
  | .relaxedSwizzle => "relaxed_swizzle"
  | .relaxedMin _ => "relaxed_min" | .relaxedMax _ => "relaxed_max"
  | .relaxedQ15Mulr => "relaxed_q15mulr_s" | .relaxedDot => "relaxed_dot_i8x16_i7x16_s"

def vecBinOpShape : VecBinOp → String
  | .add s | .sub s | .mul s | .min _ s | .max _ s | .eq s | .ne s
  | .lt _ s | .gt _ s | .le _ s | .ge _ s => shape s
  | .div f | .pmin f | .pmax f => floatShape f
  | .dot => "i32x4"
  | .narrow _ w | .avgr w | .addSat _ w | .subSat _ w => smallShape w
  | .and | .or | .xor | .andNot => "v128"
  | .swizzle | .relaxedSwizzle => "i8x16"
  | .q15MulrSat => "i16x8"
  | .relaxedMin s | .relaxedMax s => shape s
  | .relaxedQ15Mulr => "i16x8" | .relaxedDot => "i16x8"
  | .extMulLow _ w | .extMulHigh _ w => wideShape w

def vecUnOp (op : VecUnOp) : Option String :=
  gate (Binary.vecUnOpCode op) (vecUnOpShape op ++ "." ++ vecUnOpName op)

def vecBinOp (op : VecBinOp) : Option String :=
  gate (Binary.vecBinOpCode op) (vecBinOpShape op ++ "." ++ vecBinOpName op)

def vecTest (op : VecTestOp) : Option String :=
  gate (Binary.vecTestCode op) <| match op with
    | .anyTrue => "v128.any_true"
    | .allTrue s => shape s ++ ".all_true"

def vecShift (op : VecShiftOp) : Option String :=
  gate (Binary.vecShiftCode op) <| match op with
    | .shl s => shape s ++ ".shl"
    | .shr sg s => signage (shape s ++ ".shr") sg

def vecBitmask (s : VecShape) : Option String :=
  gate (Binary.vecBitmaskCode s) (shape s ++ ".bitmask")

def vecTernOp (op : VecTernOp) : Option String :=
  gate (Binary.vecTernOpCode op) <| match op with
    | .relaxedMAdd f => floatShape f ++ ".relaxed_madd"
    | .relaxedNMAdd f => floatShape f ++ ".relaxed_nmadd"
    | .relaxedLaneSelect s => shape s ++ ".relaxed_laneselect"
    | .relaxedDotAdd => "i32x4.relaxed_dot_i8x16_i7x16_add_s"

def vecExtract (s : VecShape) (sg : Option Signage) : Option String :=
  gate (Binary.vecExtractCode s sg) (optSignage (shape s ++ ".extract_lane") sg)

def vecLoad : VecLoadOp → String
  | .load128 => "v128.load" | .load8x8S => "v128.load8x8_s" | .load8x8U => "v128.load8x8_u"
  | .load16x4S => "v128.load16x4_s" | .load16x4U => "v128.load16x4_u"
  | .load32x2S => "v128.load32x2_s" | .load32x2U => "v128.load32x2_u"
  | .load32Zero => "v128.load32_zero" | .load64Zero => "v128.load64_zero"

/-! ## Memory accesses -/

def load (t : NumType) : String := numType t ++ ".load"
def store (t : NumType) : String := numType t ++ ".store"

def loadS (t : IntKind) (w : NarrowWidth) (s : Signage) : Option String :=
  gate (Binary.loadSCode t w s) (signage (intKind t ++ ".load" ++ narrowBits w) s)

def storeS (t : IntKind) (w : NarrowWidth) : Option String :=
  gate (Binary.storeSCode t w) (intKind t ++ ".store" ++ narrowBits w)

def atomic (op : AtomicOp) : Option String := gate (Atomics.opcode? op) (Atomics.name op)

/-! ## Natural alignments, in bytes -/

def numTypeAlign : NumType → Nat | .i32 | .f32 => 4 | .i64 | .f64 => 8
def narrowAlign : NarrowWidth → Nat | .w8 => 1 | .w16 => 2 | .w32 => 4
def laneAlign : LaneWidth → Nat | .i8 => 1 | .i16 => 2 | .i32 => 4 | .i64 => 8

def vecLoadAlign : VecLoadOp → Nat
  | .load128 => 16
  | .load8x8S | .load8x8U | .load16x4S | .load16x4U | .load32x2S | .load32x2U
  | .load64Zero => 8
  | .load32Zero => 4

/-- `Atomics.natural_align_log2`, as a byte count: the access width. -/
def atomicAlign : AtomicOp → Nat
  | .notify => 4
  | .wait .i32 => 4 | .wait .i64 => 8
  | .load t none | .store t none | .rmw _ t none => match t with | .i32 => 4 | .i64 => 8
  | .load _ (some w) | .store _ (some w) | .rmw _ _ (some w) => narrowAlign w

end Silmaril.Wasm.Wax.Full.Wat
