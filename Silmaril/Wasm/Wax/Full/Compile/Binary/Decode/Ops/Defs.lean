module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs

@[expose] public section

/-! # Opcode tables of the Wax target decoder

The decoder does not keep opcode tables of its own. Each operator family is listed in
full here, and the decoder looks up a sub-opcode by searching that list for the
operator that the encoder (`Full.Binary.unOpCode`, `vecBinOpCode`, …) maps to it. So
the decoder and the encoder cannot drift apart. `Ops.Thms` proves that each list is
complete and that the lookup inverts the encoder's table.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

open Target

/-- The operator of `all` that `code` maps to `c`, if any. -/
def ofCode {α : Type} (all : List α) (code : α → Option Nat) (c : Nat) : Option α :=
  all.find? (code · == some c)

def signages : List Signage := [.signed, .unsigned]
def floatKinds : List FloatKind := [.f32, .f64]
def intKinds : List IntKind := [.i32, .i64]
def narrowWidths : List NarrowWidth := [.w8, .w16, .w32]
def smallInts : List SmallInt := [.i8, .i16]
def halves : List Half := [.low, .high]
def shapes : List VecShape := [.i8x16, .i16x8, .i32x4, .i64x2, .f32x4, .f64x2]
def optSignages : List (Option Signage) := [none, some .signed, some .unsigned]

def IntUnOp.all : List IntUnOp :=
  [.clz, .ctz, .popcnt, .eqz]
  ++ floatKinds.flatMap (fun f => signages.map (.trunc f))
  ++ floatKinds.flatMap (fun f => signages.map (.truncSat f))
  ++ [.reinterpret] ++ narrowWidths.map .extendS

def FloatUnOp.all : List FloatUnOp :=
  [.neg, .abs, .ceil, .floor, .trunc, .nearest, .sqrt]
  ++ intKinds.flatMap (fun i => signages.map (.convert i)) ++ [.reinterpret]

def IntBinOp.all : List IntBinOp :=
  [.add, .sub, .mul] ++ signages.map .div ++ signages.map .rem
  ++ [.and, .or, .xor, .shl] ++ signages.map .shr ++ [.rotl, .rotr, .eq, .ne]
  ++ signages.map .lt ++ signages.map .gt ++ signages.map .le ++ signages.map .ge

def FloatBinOp.all : List FloatBinOp :=
  [.add, .sub, .mul, .div, .min, .max, .copySign, .eq, .ne, .lt, .gt, .le, .ge]

def NumOp.all {I F : Type} (is : List I) (fs : List F) : List (NumOp I F) :=
  is.map .i32 ++ is.map .i64 ++ fs.map .f32 ++ fs.map .f64

def unOps : List (NumOp IntUnOp FloatUnOp) := NumOp.all IntUnOp.all FloatUnOp.all
def binOps : List (NumOp IntBinOp FloatBinOp) := NumOp.all IntBinOp.all FloatBinOp.all

def VecUnOp.all : List VecUnOp :=
  shapes.map .neg ++ shapes.map .abs ++ floatKinds.map .sqrt ++ [.not]
  ++ floatKinds.flatMap (fun f => signages.map (.truncSat f))
  ++ floatKinds.flatMap (fun f => signages.map (.convert f))
  ++ halves.flatMap (fun h => narrowWidths.flatMap fun w => signages.map (.extend h w))
  ++ [.promote, .demote]
  ++ floatKinds.map .ceil ++ floatKinds.map .floor ++ floatKinds.map .trunc
  ++ floatKinds.map .nearest ++ [.popcnt]
  ++ signages.flatMap (fun s => smallInts.map (.extAddPairwise s))
  ++ signages.map .relaxedTrunc ++ signages.map .relaxedTruncZero

def VecBinOp.all : List VecBinOp :=
  shapes.map .add ++ shapes.map .sub ++ shapes.map .mul ++ floatKinds.map .div
  ++ optSignages.flatMap (fun s => shapes.map (.min s))
  ++ optSignages.flatMap (fun s => shapes.map (.max s))
  ++ floatKinds.map .pmin ++ floatKinds.map .pmax ++ smallInts.map .avgr ++ [.q15MulrSat]
  ++ signages.flatMap (fun s => smallInts.map (.addSat s))
  ++ signages.flatMap (fun s => smallInts.map (.subSat s))
  ++ [.dot] ++ shapes.map .eq ++ shapes.map .ne
  ++ optSignages.flatMap (fun s => shapes.map (.lt s))
  ++ optSignages.flatMap (fun s => shapes.map (.gt s))
  ++ optSignages.flatMap (fun s => shapes.map (.le s))
  ++ optSignages.flatMap (fun s => shapes.map (.ge s))
  ++ [.and, .or, .xor, .andNot]
  ++ signages.flatMap (fun s => smallInts.map (.narrow s)) ++ [.swizzle]
  ++ signages.flatMap (fun s => narrowWidths.map (.extMulLow s))
  ++ signages.flatMap (fun s => narrowWidths.map (.extMulHigh s))
  ++ [.relaxedSwizzle] ++ shapes.map .relaxedMin ++ shapes.map .relaxedMax
  ++ [.relaxedQ15Mulr, .relaxedDot]

def VecTernOp.all : List VecTernOp :=
  floatKinds.map .relaxedMAdd ++ floatKinds.map .relaxedNMAdd
  ++ shapes.map .relaxedLaneSelect ++ [.relaxedDotAdd]

def VecTestOp.all : List VecTestOp := [.anyTrue] ++ shapes.map .allTrue

def VecShiftOp.all : List VecShiftOp :=
  shapes.map .shl ++ signages.flatMap (fun s => shapes.map (.shr s))

def VecLoadOp.all : List VecLoadOp :=
  [.load128, .load8x8S, .load8x8U, .load16x4S, .load16x4U, .load32x2S, .load32x2U,
   .load32Zero, .load64Zero]

def NumType.all : List NumType := [.i32, .i64, .f32, .f64]

def LaneWidth.all : List LaneWidth := [.i8, .i16, .i32, .i64]

/-- `(type, width, signedness)` of the narrow integer loads. -/
def loadSOps : List (IntKind × NarrowWidth × Signage) :=
  intKinds.flatMap fun t => narrowWidths.flatMap fun w => signages.map fun s => (t, w, s)

/-- `(type, width)` of the narrow integer stores. -/
def storeSOps : List (IntKind × NarrowWidth) :=
  intKinds.flatMap fun t => narrowWidths.map fun w => (t, w)

/-- `(shape, signedness)` of `extract_lane`. -/
def extractOps : List (VecShape × Option Signage) :=
  shapes.flatMap fun s => optSignages.map fun g => (s, g)

/-- The single-byte opcode of a `unOp`. -/
def unOpByte (op : NumOp IntUnOp FloatUnOp) : Option Nat :=
  match unOpCode op with | some (.inl c) => some c | _ => none

/-- The `0xFC` sub-opcode of a `unOp` (saturating truncations). -/
def unOpFC (op : NumOp IntUnOp FloatUnOp) : Option Nat :=
  match unOpCode op with | some (.inr c) => some c | _ => none

/-- `vec.load` sub-opcodes, `vecLoadCode` as a partial table. -/
def vecLoadCode? (op : VecLoadOp) : Option Nat := some (vecLoadCode op)

/-- `vN.load_splat` sub-opcodes. -/
def loadSplatCode : LaneWidth → Nat | .i8 => 7 | .i16 => 8 | .i32 => 9 | .i64 => 10

/-- `v128.loadN_lane` sub-opcodes. -/
def loadLaneCode : LaneWidth → Nat | .i8 => 84 | .i16 => 85 | .i32 => 86 | .i64 => 87

/-- `v128.storeN_lane` sub-opcodes. -/
def storeLaneCode : LaneWidth → Nat | .i8 => 88 | .i16 => 89 | .i32 => 90 | .i64 => 91

end Silmaril.Wasm.Wax.Full.Binary.Decode
