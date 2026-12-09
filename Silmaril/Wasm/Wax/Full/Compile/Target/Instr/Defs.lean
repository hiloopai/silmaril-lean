module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Types.Defs

@[expose] public section

/-! # Wax full lowering: target instruction syntax

The WebAssembly instruction syntax the Wax compiler emits, transcribed from
`src/lib-wasm/ast.mli` (`Make_instructions` and the operator types above it) of
[ocsigen/wax](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
at commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` (release 0.3.0).

The instruction type is parametric in a `Spelling`, the counterpart of upstream's functor
argument `X`: how indices, labels, type uses, value-type aliases, scalar constants and
`v128` constants are spelled. `Spelling.binary` is upstream's `Ast.Binary` instance.

Upstream's polymorphic variants become small enumerations (`Width`, `Half`, …) shared
across operators. Upstream rejects a handful of syntactically representable but
non-existent instructions at encoding time (`i32.extend32_s`, `f32x4.all_true`,
`i8x16.mul`, …); here they stay representable and the encoder reports them as errors.

Representation differences, none observable in the emitted formats:
* Upstream keeps an instruction's advisory hints (`Hints.t`, the branch-hinting and
  compilation-hints proposals) in a record field; here a `hinted` node wraps the
  instruction it decorates. The encoder records the hints at the inner opcode's offset,
  exactly where upstream's `hint_sink` puts them.
* Immediates are in text order in both instances: `memoryInit mem data` and
  `tableInit table elem`. Upstream's binary instance swaps them to the wire order
  (`text_to_binary.ml`); here the binary encoder writes the wire order.
* Source locations and the `Folded` wrapper (a WAT layout device, no opcode of its own)
  are not modelled; WAT folding is a printer option.
-/

namespace Silmaril.Wasm.Wax.Full.Target

/-- `signage`. -/
inductive Signage where
  | signed | unsigned
  deriving Repr, DecidableEq, Inhabited

/-- `[ `F32 | `F64 ]` and `[ `I32 | `I64 ]`. -/
inductive FloatKind where
  | f32 | f64
  deriving Repr, DecidableEq, Inhabited

inductive IntKind where
  | i32 | i64
  deriving Repr, DecidableEq, Inhabited

/-- `[ `_8 | `_16 | `_32 ]` and `[ `I8 | `I16 | `I32 ]`: a narrow access width. -/
inductive NarrowWidth where
  | w8 | w16 | w32
  deriving Repr, DecidableEq, Inhabited

/-- `[ `I8 | `I16 ]`. -/
inductive SmallInt where
  | i8 | i16
  deriving Repr, DecidableEq, Inhabited

/-- `[ `I8 | `I16 | `I32 | `I64 ]`: a SIMD lane width. -/
inductive LaneWidth where
  | i8 | i16 | i32 | i64
  deriving Repr, DecidableEq, Inhabited

/-- `[ `Low | `High ]`. -/
inductive Half where
  | low | high
  deriving Repr, DecidableEq, Inhabited

/-- `int_un_op`. -/
inductive IntUnOp where
  | clz | ctz | popcnt | eqz
  | trunc (f : FloatKind) (s : Signage)
  | truncSat (f : FloatKind) (s : Signage)
  | reinterpret
  | extendS (w : NarrowWidth)
  deriving Repr, DecidableEq, Inhabited

/-- `int_bin_op`. -/
inductive IntBinOp where
  | add | sub | mul
  | div (s : Signage) | rem (s : Signage)
  | and | or | xor | shl
  | shr (s : Signage)
  | rotl | rotr | eq | ne
  | lt (s : Signage) | gt (s : Signage) | le (s : Signage) | ge (s : Signage)
  deriving Repr, DecidableEq, Inhabited

/-- `float_un_op`. -/
inductive FloatUnOp where
  | neg | abs | ceil | floor | trunc | nearest | sqrt
  | convert (i : IntKind) (s : Signage)
  | reinterpret
  deriving Repr, DecidableEq, Inhabited

/-- `float_bin_op`. -/
inductive FloatBinOp where
  | add | sub | mul | div | min | max | copySign | eq | ne | lt | gt | le | ge
  deriving Repr, DecidableEq, Inhabited

/-- `('i32, 'i64, 'f32, 'f64) op`, specialised to one operator kind per width class. -/
inductive NumOp (I F : Type) where
  | i32 (op : I) | i64 (op : I) | f32 (op : F) | f64 (op : F)
  deriving Repr, DecidableEq, Inhabited

/-- `num_type`. -/
inductive NumType where
  | i32 | i64 | f32 | f64
  deriving Repr, DecidableEq, Inhabited

/-- `vec_shape`. -/
inductive VecShape where
  | i8x16 | i16x8 | i32x4 | i64x2 | f32x4 | f64x2
  deriving Repr, DecidableEq, Inhabited

/-- `vec_un_op` (SIMD and relaxed SIMD). -/
inductive VecUnOp where
  | neg (s : VecShape) | abs (s : VecShape) | sqrt (f : FloatKind) | not
  | truncSat (f : FloatKind) (s : Signage) | convert (f : FloatKind) (s : Signage)
  | extend (h : Half) (w : NarrowWidth) (s : Signage)
  | promote | demote
  | ceil (f : FloatKind) | floor (f : FloatKind) | trunc (f : FloatKind)
  | nearest (f : FloatKind)
  | popcnt
  | extAddPairwise (s : Signage) (w : SmallInt)
  | relaxedTrunc (s : Signage) | relaxedTruncZero (s : Signage)
  deriving Repr, DecidableEq, Inhabited

/-- `vec_bin_op` (SIMD and relaxed SIMD). -/
inductive VecBinOp where
  | add (s : VecShape) | sub (s : VecShape) | mul (s : VecShape) | div (f : FloatKind)
  | min (sg : Option Signage) (s : VecShape) | max (sg : Option Signage) (s : VecShape)
  | pmin (f : FloatKind) | pmax (f : FloatKind)
  | avgr (w : SmallInt) | q15MulrSat
  | addSat (sg : Signage) (w : SmallInt) | subSat (sg : Signage) (w : SmallInt)
  | dot
  | eq (s : VecShape) | ne (s : VecShape)
  | lt (sg : Option Signage) (s : VecShape) | gt (sg : Option Signage) (s : VecShape)
  | le (sg : Option Signage) (s : VecShape) | ge (sg : Option Signage) (s : VecShape)
  | and | or | xor | andNot
  | narrow (sg : Signage) (w : SmallInt)
  | swizzle
  | extMulLow (sg : Signage) (w : NarrowWidth) | extMulHigh (sg : Signage) (w : NarrowWidth)
  | relaxedSwizzle | relaxedMin (s : VecShape) | relaxedMax (s : VecShape)
  | relaxedQ15Mulr | relaxedDot
  deriving Repr, DecidableEq, Inhabited

/-- `vec_test_op`. -/
inductive VecTestOp where
  | anyTrue | allTrue (s : VecShape)
  deriving Repr, DecidableEq, Inhabited

/-- `vec_shift_op`. -/
inductive VecShiftOp where
  | shl (s : VecShape) | shr (sg : Signage) (s : VecShape)
  deriving Repr, DecidableEq, Inhabited

/-- `vec_tern_op` (relaxed SIMD). -/
inductive VecTernOp where
  | relaxedMAdd (f : FloatKind) | relaxedNMAdd (f : FloatKind)
  | relaxedLaneSelect (s : VecShape) | relaxedDotAdd
  deriving Repr, DecidableEq, Inhabited

/-- `vec_load_op`. -/
inductive VecLoadOp where
  | load128 | load8x8S | load8x8U | load16x4S | load16x4U | load32x2S | load32x2U
  | load32Zero | load64Zero
  deriving Repr, DecidableEq, Inhabited

/-- `atomic_rmwop` (threads). -/
inductive AtomicRmwOp where
  | add | sub | and | or | xor | xchg | cmpxchg
  deriving Repr, DecidableEq, Inhabited

/-- `atomicop` (threads). The width is `none` for the value type's full width and
`some w` for a narrower, zero-extended access (the `_u` mnemonics). -/
inductive AtomicOp where
  | notify
  | wait (t : IntKind)
  | load (t : IntKind) (w : Option NarrowWidth)
  | store (t : IntKind) (w : Option NarrowWidth)
  | rmw (op : AtomicRmwOp) (t : IntKind) (w : Option NarrowWidth)
  deriving Repr, DecidableEq, Inhabited

/-- `memarg`; `align` is the alignment in bytes, as written in WAT. -/
structure MemArg where
  offset : Nat
  align : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `Hints.t`: advisory code metadata (branch-hinting and compilation-hints
proposals). `freq` is the raw `metadata.code.instr_freq` byte; `targets` lists
`metadata.code.call_targets` pairs (function, percentage). -/
structure Hints (ι : Type) where
  branch : Option Bool := none
  freq : Option Nat := none
  targets : Option (List (ι × Nat)) := none
  deriving Repr, DecidableEq, Inhabited

/-- `Hints.priority`: the per-function `metadata.code.compilation_priority` entry. -/
structure Priority where
  compilation : Nat
  optimization : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- The spelling of an instruction's components (upstream functor argument `X`). -/
structure Spelling where
  Idx : Type
  Label : Type
  TypeUse : Type
  Alias : Type
  Const : Type
  V128 : Type
  /-- The condition of an unresolved `(@if …)` (conditional compilation). The binary
  instance has none (`Empty`): conditionals are resolved before binary output, as
  upstream requires (`Conditional_in_binary`). -/
  Cond : Type
  /-- A witness that text-only syntax may occur: `Unit` in the text instance, `Empty` in
  the binary one. It guards `Instr.sugar`. -/
  TextOnly : Type

/-- A binary scalar constant, as its bit pattern (upstream keeps `f32` as its raw
`Int32` and `f64` as an OCaml float; the bit pattern is what both encode). -/
inductive BConst where
  | i32 (bits : UInt32) | i64 (bits : UInt64) | f32 (bits : UInt32) | f64 (bits : UInt64)
  deriving Repr, DecidableEq, Inhabited

/-- `Ast.Binary`: numeric indices, unlabelled blocks, type uses as type indices,
no aliases; a `v128` is its 16 little-endian bytes. -/
abbrev Spelling.binary : Spelling where
  Idx := Nat
  Label := Unit
  TypeUse := Nat
  Alias := Empty
  Const := BConst
  V128 := ByteArray
  Cond := Empty
  TextOnly := Empty

/-- `blocktype`. -/
inductive BlockType (R : Spelling) where
  | typeUse (t : R.TypeUse)
  | valType (t : ValType R.Idx R.Alias)

/-- `catch` (exception handling, `try_table`). -/
inductive Catch (R : Spelling) where
  | catch (tag label : R.Idx)
  | catchRef (tag label : R.Idx)
  | catchAll (label : R.Idx)
  | catchAllRef (label : R.Idx)

/-- `on_clause` (stack switching handlers). -/
inductive OnClause (R : Spelling) where
  | onLabel (tag label : R.Idx)
  | onSwitch (tag : R.Idx)

/-- The Wax-only instruction notations of upstream's text instance (`String`, `Char`):
`(@string $t? "…" …)`, a string literal as an array of its bytes or UTF-16 code units,
and `(@char "c")`, a character's code point. -/
inductive Sugar (ι : Type) where
  /-- `(@string $t? "…")`: `ty = none` is the default string type; `parts` are the
  literal's byte strings, as written (concatenated). -/
  | string (ty : Option ι) (parts : List (List UInt8))
  /-- `(@char "c")`. -/
  | char (c : Char)
  deriving Repr, DecidableEq, Inhabited

/-- `instr_desc`, without the WAT-only `Folded` layout node, plus the `hinted` wrapper.
Upstream's `If_annotation` is `ifAnnotation`, and its `String` and `Char` are `sugar`; all
three are text-only (`Spelling.binary` makes them uninhabited). -/
inductive Instr (R : Spelling) where
  | block (label : R.Label) (typ : Option (BlockType R)) (body : List (Instr R))
  | loop (label : R.Label) (typ : Option (BlockType R)) (body : List (Instr R))
  | «if» (label : R.Label) (typ : Option (BlockType R))
      (thenBody elseBody : List (Instr R))
  | tryTable (label : R.Label) (typ : Option (BlockType R)) (catches : List (Catch R))
      (body : List (Instr R))
  /-- Legacy exception handling (`try … catch … catch_all … end`). -/
  | «try» (label : R.Label) (typ : Option (BlockType R)) (body : List (Instr R))
      (catches : List (R.Idx × List (Instr R))) (catchAll : Option (List (Instr R)))
  | unreachable | nop
  | throw (tag : R.Idx) | throwRef
  | contNew (t : R.Idx) | contBind (t₁ t₂ : R.Idx) | suspend (tag : R.Idx)
  | resume (t : R.Idx) (on : List (OnClause R))
  | resumeThrow (t tag : R.Idx) (on : List (OnClause R))
  | resumeThrowRef (t : R.Idx) (on : List (OnClause R))
  | switch (t tag : R.Idx)
  | br (l : R.Idx) | brIf (l : R.Idx) | brTable (ls : List R.Idx) (d : R.Idx)
  | brOnNull (l : R.Idx) | brOnNonNull (l : R.Idx)
  | brOnCast (l : R.Idx) (r₁ r₂ : RefType R.Idx)
  | brOnCastFail (l : R.Idx) (r₁ r₂ : RefType R.Idx)
  | brOnCastDescEq (l : R.Idx) (r₁ r₂ : RefType R.Idx)
  | brOnCastDescEqFail (l : R.Idx) (r₁ r₂ : RefType R.Idx)
  | «return»
  | call (f : R.Idx) | callRef (t : R.Idx) | callIndirect (table : R.Idx) (t : R.TypeUse)
  | returnCall (f : R.Idx) | returnCallRef (t : R.Idx)
  | returnCallIndirect (table : R.Idx) (t : R.TypeUse)
  | drop | select (types : Option (List (ValType R.Idx R.Alias)))
  | localGet (x : R.Idx) | localSet (x : R.Idx) | localTee (x : R.Idx)
  | globalGet (x : R.Idx) | globalSet (x : R.Idx)
  | load (mem : R.Idx) (m : MemArg) (t : NumType)
  | loadS (mem : R.Idx) (m : MemArg) (t : IntKind) (w : NarrowWidth) (s : Signage)
  | store (mem : R.Idx) (m : MemArg) (t : NumType)
  | storeS (mem : R.Idx) (m : MemArg) (t : IntKind) (w : NarrowWidth)
  | atomic (mem : R.Idx) (op : AtomicOp) (m : MemArg) | atomicFence
  | memorySize (mem : R.Idx) | memoryGrow (mem : R.Idx) | memoryFill (mem : R.Idx)
  | memoryCopy (dst src : R.Idx) | memoryInit (mem data : R.Idx) | dataDrop (data : R.Idx)
  | tableGet (t : R.Idx) | tableSet (t : R.Idx) | tableSize (t : R.Idx)
  | tableGrow (t : R.Idx) | tableFill (t : R.Idx)
  | tableCopy (dst src : R.Idx) | tableInit (t e : R.Idx) | elemDrop (e : R.Idx)
  | refNull (t : HeapType R.Idx) | refFunc (f : R.Idx) | refIsNull | refAsNonNull | refEq
  | refTest (t : RefType R.Idx) | refCast (t : RefType R.Idx)
  | refCastDescEq (t : RefType R.Idx) | refGetDesc (t : R.Idx)
  | structNew (t : R.Idx) | structNewDefault (t : R.Idx)
  | structNewDesc (t : R.Idx) | structNewDefaultDesc (t : R.Idx)
  | structGet (s : Option Signage) (t field : R.Idx) | structSet (t field : R.Idx)
  | arrayNew (t : R.Idx) | arrayNewDefault (t : R.Idx) | arrayNewFixed (t : R.Idx) (n : Nat)
  | arrayNewData (t d : R.Idx) | arrayNewElem (t e : R.Idx)
  | arrayGet (s : Option Signage) (t : R.Idx) | arraySet (t : R.Idx) | arrayLen
  | arrayFill (t : R.Idx) | arrayCopy (dst src : R.Idx)
  | arrayInitData (t d : R.Idx) | arrayInitElem (t e : R.Idx)
  | refI31 | i31Get (s : Signage)
  | const (c : R.Const)
  | binOp (op : NumOp IntBinOp FloatBinOp)
  | unOp (op : NumOp IntUnOp FloatUnOp)
  /-- Wide arithmetic: `i64.add128`, `i64.sub128`, `i64.mul_wide_s/u`. -/
  | add128 | sub128 | mulWide (s : Signage)
  | vecConst (v : R.V128)
  | vecUnOp (op : VecUnOp) | vecBinOp (op : VecBinOp) | vecTest (op : VecTestOp)
  | vecShift (op : VecShiftOp) | vecBitmask (s : VecShape) | vecTernOp (op : VecTernOp)
  | vecBitselect
  | vecLoad (mem : R.Idx) (op : VecLoadOp) (m : MemArg) | vecStore (mem : R.Idx) (m : MemArg)
  | vecLoadLane (mem : R.Idx) (w : LaneWidth) (m : MemArg) (lane : Nat)
  | vecStoreLane (mem : R.Idx) (w : LaneWidth) (m : MemArg) (lane : Nat)
  | vecLoadSplat (mem : R.Idx) (w : LaneWidth) (m : MemArg)
  | vecExtract (s : VecShape) (sg : Option Signage) (lane : Nat)
  | vecReplace (s : VecShape) (lane : Nat) | vecSplat (s : VecShape)
  /-- `i8x16.shuffle`: sixteen lane indices. -/
  | vecShuffle (lanes : R.V128)
  | i32WrapI64 | i64ExtendI32 (s : Signage) | f32DemoteF64 | f64PromoteF32
  | externConvertAny | anyConvertExtern
  /-- Advisory hints recorded at the wrapped instruction's opcode offset. -/
  | hinted (h : Hints R.Idx) (i : Instr R)
  /-- An unresolved instruction-level conditional (upstream `If_annotation`, the text of a
  statement-level `#[if]`): `(@if c (@then …) (@else …))`. Uninhabited in the binary
  instance (`Spelling.binary.Cond = Empty`). -/
  | ifAnnotation (c : R.Cond) (thenBody : List (Instr R)) (elseBody : Option (List (Instr R)))
  /-- A Wax notation with its expansion (text only, `R.TextOnly`): Wax WAT prints `form`,
  everything else — plain WAT, resolution, binary output — uses `expansion`, the
  instructions upstream's `--desugar` and binary output produce for it (`i32.const …` and
  `array.new_fixed` for a string, one `i32.const` for a character). -/
  | sugar (w : R.TextOnly) (form : Sugar R.Idx) (expansion : List (Instr R))

/-- Instructions of the binary instance. -/
abbrev BInstr := Instr Spelling.binary

end Silmaril.Wasm.Wax.Full.Target
