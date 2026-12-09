module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Atomics.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Leb.Defs

@[expose] public section

/-! # Binary encoding of Wax target types and instructions

The type and instruction encoders of `Encoder` in `src/lib-wasm/wasm_output.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/wasm_output.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`), on the binary instance
`Target.Spelling.binary`. Opcodes follow upstream byte for byte, including the
post-3.0 proposals the Wax target supports: stack switching (`0xE0`–`0xE6`, `cont`
types `0x5D`), wide arithmetic (`0xFC 0x13`–`0x16`), threads (`0xFE`), custom
descriptors (`0xFB 0x20`–`0x26`, exact heap type `0x62`, `describes`/`descriptor`
prefixes `0x4C`/`0x4D`), relaxed SIMD (`0xFD 0x100`–`0x113`), memory64, shared and
custom-page-size limits (flag bits `0x04`, `0x02`, `0x08`).

Where upstream fails (`assert false`, `failwith`) or silently clamps (a malformed
`align`), this encoder returns an error instead: an instruction that does not exist
(`i32.extend32_s`, `f32x4.all_true`, `i8x16.mul`, `i64x2.lt_u`, …), a lane index or an
index that does not fit its field, a `v128` that is not 16 bytes, or an alignment that
is not a power of two.

Hints are collected with the offset of the hinted opcode from the start of the
buffer being written (`Out.bytes`): encoding a function body into a fresh `Out`
gives upstream's body-relative offsets.
-/

namespace Silmaril.Wasm.Wax.Full.Binary

open Target

/-- The encoder state: bytes written so far and the hints met, by opcode offset. -/
structure Out where
  bytes : Array UInt8 := #[]
  hints : Array (Nat × Hints Nat) := #[]
  deriving Inhabited

/-- The encoder monad. -/
abbrev Enc := StateT Out (Except String)

def fail {α : Type} (msg : String) : Enc α := throw msg

def bytes (bs : List UInt8) : Enc Unit :=
  modify fun o => { o with bytes := o.bytes ++ bs.toArray }

def byte (b : Nat) : Enc Unit := bytes [b.toUInt8]

/-- A `u32` field (`uint`; indices, counts, lane numbers are `u32`). -/
def u32 (n : Nat) (what : String := "index") : Enc Unit :=
  match u32? n what with
  | .ok bs => bytes bs
  | .error e => fail e

/-- A `u64` field (`uint64`: memory offsets and limits). -/
def u64 (n : Nat) (what : String) : Enc Unit :=
  match u64? n what with
  | .ok bs => bytes bs
  | .error e => fail e

/-- A signed field of `bits` bits. -/
def sN (bits : Nat) (i : Int) (what : String) : Enc Unit :=
  match sN? bits i what with
  | .ok bs => bytes bs
  | .error e => fail e

/-- `vec f`: a `u32` count, then the elements. -/
def vec {α : Type} (f : α → Enc Unit) (l : List α) : Enc Unit := do
  u32 l.length "vector length"
  l.forM f

/-- `name`: a UTF-8 string with its byte length. -/
def name (s : String) : Enc Unit := do
  let bs := s.toUTF8
  u32 bs.size "name length"
  bytes bs.toList

/-- The two's-complement value of an `n`-bit pattern. -/
def signedOf (n : Nat) (bits : Nat) : Int :=
  if bits < 2 ^ (n - 1) then bits else (bits : Int) - 2 ^ n

/-- Little-endian bytes of the low `n` bytes of `v`. -/
def le (n v : Nat) : List UInt8 :=
  (List.range n).map fun i => (v / 2 ^ (8 * i) % 256).toUInt8

/-! ## Types -/

/-- `heaptype`. A concrete type is an `s33`; an exact one (`0x62`) a `u32`. -/
def heapType : HeapType Nat → Enc Unit
  | .noExn => byte 0x74 | .noFunc => byte 0x73 | .noExtern => byte 0x72
  | .none => byte 0x71 | .func => byte 0x70 | .extern => byte 0x6F
  | .any => byte 0x6E | .eq => byte 0x6D | .i31 => byte 0x6C
  | .struct => byte 0x6B | .array => byte 0x6A | .exn => byte 0x69
  | .cont => byte 0x68 | .noCont => byte 0x75
  | .type i => sN 33 i "type index"
  | .exact i => do byte 0x62; u32 i "type index"

/-- `reftype`: a nullable abstract reference abbreviates to its heap-type byte. -/
def refType (t : RefType Nat) : Enc Unit :=
  match t.nullable, t.typ with
  | true, .type _ | true, .exact _ => do byte 0x63; heapType t.typ
  | true, h => heapType h
  | false, h => do byte 0x64; heapType h

def valType : BValType → Enc Unit
  | .i32 => byte 0x7F | .i64 => byte 0x7E | .f32 => byte 0x7D | .f64 => byte 0x7C
  | .v128 => byte 0x7B
  | .ref r => refType r
  | .alias a => nomatch a

def mutFlag (m : Bool) : Enc Unit := byte (if m then 1 else 0)

def storageType : BStorageType → Enc Unit
  | .value v => valType v
  | .packed .i8 => byte 0x78
  | .packed .i16 => byte 0x77

def fieldType (f : BFieldType) : Enc Unit := do storageType f.typ; mutFlag f.mutable

/-- `limits`: flag bits `max` 0x01, `shared` 0x02, `i64` 0x04, page size 0x08. -/
def limits (l : Limits) : Enc Unit := do
  let flag := (if l.max.isSome then 0x01 else 0) + (if l.shared then 0x02 else 0)
    + (if l.addressType == .i64 then 0x04 else 0) + (if l.pageSizeLog2.isSome then 0x08 else 0)
  byte flag
  u64 l.min "limit"
  if let some m := l.max then u64 m "limit"
  if let some p := l.pageSizeLog2 then u32 p "page size exponent"

def globalType (t : BGlobalType) : Enc Unit := do valType t.typ; mutFlag t.mutable

def tableType (t : TableType Nat) : Enc Unit := do refType t.reftype; limits t.limits

def funcType (t : BFuncType) : Enc Unit := do
  byte 0x60
  vec (valType ·.2) t.params.toList
  vec valType t.results.toList

def compType : BCompType → Enc Unit
  | .func f => funcType f
  | .struct fs => do byte 0x5F; vec (fieldType ·.2) fs.toList
  | .array f => do byte 0x5E; fieldType f
  | .cont i => do byte 0x5D; heapType (.type i)

/-- `described_comptype`: `describes` (`0x4C`) then `descriptor` (`0x4D`). -/
def describedCompType (t : BSubType) : Enc Unit := do
  if let some x := t.describes then do byte 0x4C; u32 x "type index"
  if let some x := t.descriptor then do byte 0x4D; u32 x "type index"
  compType t.typ

/-- `subtype`: a final type without supertype has no prefix. -/
def subType (t : BSubType) : Enc Unit :=
  if t.final && t.supertype.isNone then describedCompType t
  else do
    byte (if t.final then 0x4F else 0x50)
    vec (u32 · "type index") t.supertype.toList
    describedCompType t

/-- `rectype`: a singleton group has no `0x4E` prefix. -/
def recType (t : BRecType) : Enc Unit :=
  match t.toList with
  | [(_, s)] => subType s
  | l => do byte 0x4E; vec (subType ·.2) l

/-! ## Instruction immediates -/

/-- `memarg`: `log2 align`, with bit 6 set and the memory index when it is not 0. -/
def memArg (m : MemArg) (mem : Nat) : Enc Unit := do
  let a := Nat.log2 m.align
  unless m.align ≠ 0 && 2 ^ a == m.align do
    fail s!"alignment {m.align} is not a power of two"
  if mem == 0 then do u32 a "alignment"; u64 m.offset "memory offset"
  else do u32 (a + 64) "alignment"; u32 mem "memory index"; u64 m.offset "memory offset"

def blockType : Option (BlockType Spelling.binary) → Enc Unit
  | none => byte 0x40
  | some (.valType v) => valType v
  | some (.typeUse i) => sN 33 i "type index"

def resumeTable (cs : List (OnClause Spelling.binary)) : Enc Unit :=
  vec (fun | .onLabel t l => do byte 0; u32 t "tag index"; u32 l "label"
           | .onSwitch t => do byte 1; u32 t "tag index") cs

def catchClause : Catch Spelling.binary → Enc Unit
  | .catch t l => do byte 0; u32 t "tag index"; u32 l "label"
  | .catchRef t l => do byte 1; u32 t "tag index"; u32 l "label"
  | .catchAll l => do byte 2; u32 l "label"
  | .catchAllRef l => do byte 3; u32 l "label"

/-- The cast-flags byte of `br_on_cast` and its variants. -/
def castFlags (r₁ r₂ : RefType Nat) : Nat :=
  (if r₁.nullable then 1 else 0) + (if r₂.nullable then 2 else 0)

def v128 (v : ByteArray) (what : String) : Enc Unit :=
  if v.size = 16 then bytes v.toList else fail s!"{what} is {v.size} bytes, not 16"

/-! ## Opcode tables -/

/-- Single-byte opcodes of `unOp`, and `0xFC` sub-opcodes of the saturating
truncations (`.inr`). `none`: no such instruction (`i32.extend32_s`). -/
def unOpCode : NumOp IntUnOp FloatUnOp → Option (Nat ⊕ Nat)
  | .i32 .clz => some (.inl 0x67) | .i32 .ctz => some (.inl 0x68)
  | .i32 .popcnt => some (.inl 0x69)
  | .i64 .clz => some (.inl 0x79) | .i64 .ctz => some (.inl 0x7A)
  | .i64 .popcnt => some (.inl 0x7B)
  | .f32 .abs => some (.inl 0x8B) | .f32 .neg => some (.inl 0x8C)
  | .f32 .ceil => some (.inl 0x8D) | .f32 .floor => some (.inl 0x8E)
  | .f32 .trunc => some (.inl 0x8F) | .f32 .nearest => some (.inl 0x90)
  | .f32 .sqrt => some (.inl 0x91)
  | .f64 .abs => some (.inl 0x99) | .f64 .neg => some (.inl 0x9A)
  | .f64 .ceil => some (.inl 0x9B) | .f64 .floor => some (.inl 0x9C)
  | .f64 .trunc => some (.inl 0x9D) | .f64 .nearest => some (.inl 0x9E)
  | .f64 .sqrt => some (.inl 0x9F)
  | .i32 .eqz => some (.inl 0x45) | .i64 .eqz => some (.inl 0x50)
  | .i32 (.extendS .w8) => some (.inl 0xC0) | .i32 (.extendS .w16) => some (.inl 0xC1)
  | .i64 (.extendS .w8) => some (.inl 0xC2) | .i64 (.extendS .w16) => some (.inl 0xC3)
  | .i64 (.extendS .w32) => some (.inl 0xC4)
  | .i32 (.extendS .w32) => none
  | .i32 (.trunc .f32 .signed) => some (.inl 0xA8)
  | .i32 (.trunc .f32 .unsigned) => some (.inl 0xA9)
  | .i32 (.trunc .f64 .signed) => some (.inl 0xAA)
  | .i32 (.trunc .f64 .unsigned) => some (.inl 0xAB)
  | .i64 (.trunc .f32 .signed) => some (.inl 0xAE)
  | .i64 (.trunc .f32 .unsigned) => some (.inl 0xAF)
  | .i64 (.trunc .f64 .signed) => some (.inl 0xB0)
  | .i64 (.trunc .f64 .unsigned) => some (.inl 0xB1)
  | .i32 (.truncSat .f32 .signed) => some (.inr 0x00)
  | .i32 (.truncSat .f32 .unsigned) => some (.inr 0x01)
  | .i32 (.truncSat .f64 .signed) => some (.inr 0x02)
  | .i32 (.truncSat .f64 .unsigned) => some (.inr 0x03)
  | .i64 (.truncSat .f32 .signed) => some (.inr 0x04)
  | .i64 (.truncSat .f32 .unsigned) => some (.inr 0x05)
  | .i64 (.truncSat .f64 .signed) => some (.inr 0x06)
  | .i64 (.truncSat .f64 .unsigned) => some (.inr 0x07)
  | .f32 (.convert .i32 .signed) => some (.inl 0xB2)
  | .f32 (.convert .i32 .unsigned) => some (.inl 0xB3)
  | .f32 (.convert .i64 .signed) => some (.inl 0xB4)
  | .f32 (.convert .i64 .unsigned) => some (.inl 0xB5)
  | .f64 (.convert .i32 .signed) => some (.inl 0xB7)
  | .f64 (.convert .i32 .unsigned) => some (.inl 0xB8)
  | .f64 (.convert .i64 .signed) => some (.inl 0xB9)
  | .f64 (.convert .i64 .unsigned) => some (.inl 0xBA)
  | .i32 .reinterpret => some (.inl 0xBC) | .i64 .reinterpret => some (.inl 0xBD)
  | .f32 .reinterpret => some (.inl 0xBE) | .f64 .reinterpret => some (.inl 0xBF)

/-- Opcodes of the integer binary operators: base `0x6A` (i32) or `0x7C` (i64) for
arithmetic, `0x46`/`0x51` for comparisons. -/
def intBinOpCode (is64 : Bool) : IntBinOp → Nat
  | .add => if is64 then 0x7C else 0x6A | .sub => if is64 then 0x7D else 0x6B
  | .mul => if is64 then 0x7E else 0x6C
  | .div .signed => if is64 then 0x7F else 0x6D | .div .unsigned => if is64 then 0x80 else 0x6E
  | .rem .signed => if is64 then 0x81 else 0x6F | .rem .unsigned => if is64 then 0x82 else 0x70
  | .and => if is64 then 0x83 else 0x71 | .or => if is64 then 0x84 else 0x72
  | .xor => if is64 then 0x85 else 0x73 | .shl => if is64 then 0x86 else 0x74
  | .shr .signed => if is64 then 0x87 else 0x75 | .shr .unsigned => if is64 then 0x88 else 0x76
  | .rotl => if is64 then 0x89 else 0x77 | .rotr => if is64 then 0x8A else 0x78
  | .eq => if is64 then 0x51 else 0x46 | .ne => if is64 then 0x52 else 0x47
  | .lt .signed => if is64 then 0x53 else 0x48 | .lt .unsigned => if is64 then 0x54 else 0x49
  | .gt .signed => if is64 then 0x55 else 0x4A | .gt .unsigned => if is64 then 0x56 else 0x4B
  | .le .signed => if is64 then 0x57 else 0x4C | .le .unsigned => if is64 then 0x58 else 0x4D
  | .ge .signed => if is64 then 0x59 else 0x4E | .ge .unsigned => if is64 then 0x5A else 0x4F

/-- Opcodes of the float binary operators. -/
def floatBinOpCode (is64 : Bool) : FloatBinOp → Nat
  | .add => if is64 then 0xA0 else 0x92 | .sub => if is64 then 0xA1 else 0x93
  | .mul => if is64 then 0xA2 else 0x94 | .div => if is64 then 0xA3 else 0x95
  | .min => if is64 then 0xA4 else 0x96 | .max => if is64 then 0xA5 else 0x97
  | .copySign => if is64 then 0xA6 else 0x98
  | .eq => if is64 then 0x61 else 0x5B | .ne => if is64 then 0x62 else 0x5C
  | .lt => if is64 then 0x63 else 0x5D | .gt => if is64 then 0x64 else 0x5E
  | .le => if is64 then 0x65 else 0x5F | .ge => if is64 then 0x66 else 0x60

def binOpCode : NumOp IntBinOp FloatBinOp → Nat
  | .i32 op => intBinOpCode false op | .i64 op => intBinOpCode true op
  | .f32 op => floatBinOpCode false op | .f64 op => floatBinOpCode true op

/-- `0xFD` sub-opcodes of the vector unary operators. -/
def vecUnOpCode : VecUnOp → Option Nat
  | .not => some 77 | .demote => some 94 | .promote => some 95
  | .abs .i8x16 => some 96 | .neg .i8x16 => some 97 | .popcnt => some 98
  | .ceil .f32 => some 103 | .floor .f32 => some 104 | .trunc .f32 => some 105
  | .nearest .f32 => some 106 | .ceil .f64 => some 116 | .floor .f64 => some 117
  | .trunc .f64 => some 122
  | .extAddPairwise .signed .i8 => some 124 | .extAddPairwise .unsigned .i8 => some 125
  | .extAddPairwise .signed .i16 => some 126 | .extAddPairwise .unsigned .i16 => some 127
  | .abs .i16x8 => some 128 | .neg .i16x8 => some 129
  | .extend .low .w8 .signed => some 135 | .extend .high .w8 .signed => some 136
  | .extend .low .w8 .unsigned => some 137 | .extend .high .w8 .unsigned => some 138
  | .nearest .f64 => some 148
  | .abs .i32x4 => some 160 | .neg .i32x4 => some 161
  | .extend .low .w16 .signed => some 167 | .extend .high .w16 .signed => some 168
  | .extend .low .w16 .unsigned => some 169 | .extend .high .w16 .unsigned => some 170
  | .abs .i64x2 => some 192 | .neg .i64x2 => some 193
  | .extend .low .w32 .signed => some 199 | .extend .high .w32 .signed => some 200
  | .extend .low .w32 .unsigned => some 201 | .extend .high .w32 .unsigned => some 202
  | .abs .f32x4 => some 224 | .neg .f32x4 => some 225 | .sqrt .f32 => some 227
  | .abs .f64x2 => some 236 | .neg .f64x2 => some 237 | .sqrt .f64 => some 239
  | .truncSat .f32 .signed => some 248 | .truncSat .f32 .unsigned => some 249
  | .convert .f32 .signed => some 250 | .convert .f32 .unsigned => some 251
  | .truncSat .f64 .signed => some 252 | .truncSat .f64 .unsigned => some 253
  | .convert .f64 .signed => some 254 | .convert .f64 .unsigned => some 255
  | .relaxedTrunc .signed => some 0x101 | .relaxedTrunc .unsigned => some 0x102
  | .relaxedTruncZero .signed => some 0x103 | .relaxedTruncZero .unsigned => some 0x104

/-- `0xFD` sub-opcodes of the vector binary operators. -/
def vecBinOpCode : VecBinOp → Option Nat
  | .swizzle => some 14
  | .eq .i8x16 => some 35 | .ne .i8x16 => some 36
  | .lt (some .signed) .i8x16 => some 37 | .lt (some .unsigned) .i8x16 => some 38
  | .gt (some .signed) .i8x16 => some 39 | .gt (some .unsigned) .i8x16 => some 40
  | .le (some .signed) .i8x16 => some 41 | .le (some .unsigned) .i8x16 => some 42
  | .ge (some .signed) .i8x16 => some 43 | .ge (some .unsigned) .i8x16 => some 44
  | .eq .i16x8 => some 45 | .ne .i16x8 => some 46
  | .lt (some .signed) .i16x8 => some 47 | .lt (some .unsigned) .i16x8 => some 48
  | .gt (some .signed) .i16x8 => some 49 | .gt (some .unsigned) .i16x8 => some 50
  | .le (some .signed) .i16x8 => some 51 | .le (some .unsigned) .i16x8 => some 52
  | .ge (some .signed) .i16x8 => some 53 | .ge (some .unsigned) .i16x8 => some 54
  | .eq .i32x4 => some 55 | .ne .i32x4 => some 56
  | .lt (some .signed) .i32x4 => some 57 | .lt (some .unsigned) .i32x4 => some 58
  | .gt (some .signed) .i32x4 => some 59 | .gt (some .unsigned) .i32x4 => some 60
  | .le (some .signed) .i32x4 => some 61 | .le (some .unsigned) .i32x4 => some 62
  | .ge (some .signed) .i32x4 => some 63 | .ge (some .unsigned) .i32x4 => some 64
  | .eq .f32x4 => some 65 | .ne .f32x4 => some 66
  | .lt none .f32x4 => some 67 | .gt none .f32x4 => some 68
  | .le none .f32x4 => some 69 | .ge none .f32x4 => some 70
  | .eq .f64x2 => some 71 | .ne .f64x2 => some 72
  | .lt none .f64x2 => some 73 | .gt none .f64x2 => some 74
  | .le none .f64x2 => some 75 | .ge none .f64x2 => some 76
  | .and => some 78 | .andNot => some 79 | .or => some 80 | .xor => some 81
  | .narrow .signed .i8 => some 101 | .narrow .unsigned .i8 => some 102
  | .add .i8x16 => some 110 | .addSat .signed .i8 => some 111
  | .addSat .unsigned .i8 => some 112 | .sub .i8x16 => some 113
  | .subSat .signed .i8 => some 114 | .subSat .unsigned .i8 => some 115
  | .min (some .signed) .i8x16 => some 118 | .min (some .unsigned) .i8x16 => some 119
  | .max (some .signed) .i8x16 => some 120 | .max (some .unsigned) .i8x16 => some 121
  | .avgr .i8 => some 123 | .q15MulrSat => some 130
  | .narrow .signed .i16 => some 133 | .narrow .unsigned .i16 => some 134
  | .add .i16x8 => some 142 | .addSat .signed .i16 => some 143
  | .addSat .unsigned .i16 => some 144 | .sub .i16x8 => some 145
  | .subSat .signed .i16 => some 146 | .subSat .unsigned .i16 => some 147
  | .mul .i16x8 => some 149
  | .min (some .signed) .i16x8 => some 150 | .min (some .unsigned) .i16x8 => some 151
  | .max (some .signed) .i16x8 => some 152 | .max (some .unsigned) .i16x8 => some 153
  | .avgr .i16 => some 155
  | .extMulLow .signed .w8 => some 156 | .extMulHigh .signed .w8 => some 157
  | .extMulLow .unsigned .w8 => some 158 | .extMulHigh .unsigned .w8 => some 159
  | .add .i32x4 => some 174 | .sub .i32x4 => some 177 | .mul .i32x4 => some 181
  | .min (some .signed) .i32x4 => some 182 | .min (some .unsigned) .i32x4 => some 183
  | .max (some .signed) .i32x4 => some 184 | .max (some .unsigned) .i32x4 => some 185
  | .dot => some 186
  | .extMulLow .signed .w16 => some 188 | .extMulHigh .signed .w16 => some 189
  | .extMulLow .unsigned .w16 => some 190 | .extMulHigh .unsigned .w16 => some 191
  | .add .i64x2 => some 206 | .sub .i64x2 => some 209 | .mul .i64x2 => some 213
  | .eq .i64x2 => some 214 | .ne .i64x2 => some 215
  | .lt (some .signed) .i64x2 => some 216 | .gt (some .signed) .i64x2 => some 217
  | .le (some .signed) .i64x2 => some 218 | .ge (some .signed) .i64x2 => some 219
  | .extMulLow .signed .w32 => some 220 | .extMulHigh .signed .w32 => some 221
  | .extMulLow .unsigned .w32 => some 222 | .extMulHigh .unsigned .w32 => some 223
  | .add .f32x4 => some 228 | .sub .f32x4 => some 229 | .mul .f32x4 => some 230
  | .div .f32 => some 231 | .min none .f32x4 => some 232 | .max none .f32x4 => some 233
  | .pmin .f32 => some 234 | .pmax .f32 => some 235
  | .add .f64x2 => some 240 | .sub .f64x2 => some 241 | .mul .f64x2 => some 242
  | .div .f64 => some 243 | .min none .f64x2 => some 244 | .max none .f64x2 => some 245
  | .pmin .f64 => some 246 | .pmax .f64 => some 247
  | .relaxedSwizzle => some 0x100
  | .relaxedMin .f32x4 => some 0x10D | .relaxedMax .f32x4 => some 0x10E
  | .relaxedMin .f64x2 => some 0x10F | .relaxedMax .f64x2 => some 0x110
  | .relaxedQ15Mulr => some 0x111 | .relaxedDot => some 0x112
  | _ => none

/-- `0xFD` sub-opcodes of the relaxed-SIMD ternary operators. -/
def vecTernOpCode : VecTernOp → Option Nat
  | .relaxedMAdd .f32 => some 0x105 | .relaxedNMAdd .f32 => some 0x106
  | .relaxedMAdd .f64 => some 0x107 | .relaxedNMAdd .f64 => some 0x108
  | .relaxedLaneSelect .i8x16 => some 0x109 | .relaxedLaneSelect .i16x8 => some 0x10A
  | .relaxedLaneSelect .i32x4 => some 0x10B | .relaxedLaneSelect .i64x2 => some 0x10C
  | .relaxedDotAdd => some 0x113
  | .relaxedLaneSelect _ => none

def vecTestCode : VecTestOp → Option Nat
  | .anyTrue => some 83 | .allTrue .i8x16 => some 99 | .allTrue .i16x8 => some 131
  | .allTrue .i32x4 => some 163 | .allTrue .i64x2 => some 195 | .allTrue _ => none

def vecBitmaskCode : VecShape → Option Nat
  | .i8x16 => some 100 | .i16x8 => some 132 | .i32x4 => some 164 | .i64x2 => some 196
  | _ => none

def vecShiftCode : VecShiftOp → Option Nat
  | .shl .i8x16 => some 107 | .shr .signed .i8x16 => some 108
  | .shr .unsigned .i8x16 => some 109
  | .shl .i16x8 => some 139 | .shr .signed .i16x8 => some 140
  | .shr .unsigned .i16x8 => some 141
  | .shl .i32x4 => some 171 | .shr .signed .i32x4 => some 172
  | .shr .unsigned .i32x4 => some 173
  | .shl .i64x2 => some 203 | .shr .signed .i64x2 => some 204
  | .shr .unsigned .i64x2 => some 205
  | _ => none

def vecLoadCode : VecLoadOp → Nat
  | .load128 => 0 | .load8x8S => 1 | .load8x8U => 2 | .load16x4S => 3 | .load16x4U => 4
  | .load32x2S => 5 | .load32x2U => 6 | .load32Zero => 92 | .load64Zero => 93

def vecSplatCode : VecShape → Nat
  | .i8x16 => 15 | .i16x8 => 16 | .i32x4 => 17 | .i64x2 => 18 | .f32x4 => 19 | .f64x2 => 20

def vecExtractCode : VecShape → Option Signage → Option Nat
  | .i8x16, some .signed => some 21 | .i8x16, some .unsigned => some 22
  | .i16x8, some .signed => some 24 | .i16x8, some .unsigned => some 25
  | .i32x4, none => some 27 | .i64x2, none => some 29
  | .f32x4, none => some 31 | .f64x2, none => some 33
  | _, _ => none

def vecReplaceCode : VecShape → Nat
  | .i8x16 => 23 | .i16x8 => 26 | .i32x4 => 28 | .i64x2 => 30 | .f32x4 => 32 | .f64x2 => 34

/-- The number of lanes of a shape (`Simd.lane_count`). -/
def laneCount : VecShape → Nat
  | .i8x16 => 16 | .i16x8 => 8 | .i32x4 => 4 | .i64x2 => 2 | .f32x4 => 4 | .f64x2 => 2

def laneWidthCount : LaneWidth → Nat
  | .i8 => 16 | .i16 => 8 | .i32 => 4 | .i64 => 2

def laneIdx (lane bound : Nat) : Enc Unit :=
  if lane < bound then byte lane else fail s!"lane index {lane} is not below {bound}"

def loadCode : NumType → Nat
  | .i32 => 0x28 | .i64 => 0x29 | .f32 => 0x2A | .f64 => 0x2B

def storeCode : NumType → Nat
  | .i32 => 0x36 | .i64 => 0x37 | .f32 => 0x38 | .f64 => 0x39

def loadSCode : IntKind → NarrowWidth → Signage → Option Nat
  | .i32, .w8, .signed => some 0x2C | .i32, .w8, .unsigned => some 0x2D
  | .i32, .w16, .signed => some 0x2E | .i32, .w16, .unsigned => some 0x2F
  | .i64, .w8, .signed => some 0x30 | .i64, .w8, .unsigned => some 0x31
  | .i64, .w16, .signed => some 0x32 | .i64, .w16, .unsigned => some 0x33
  | .i64, .w32, .signed => some 0x34 | .i64, .w32, .unsigned => some 0x35
  | .i32, .w32, _ => none

def storeSCode : IntKind → NarrowWidth → Option Nat
  | .i32, .w8 => some 0x3A | .i32, .w16 => some 0x3B
  | .i64, .w8 => some 0x3C | .i64, .w16 => some 0x3D | .i64, .w32 => some 0x3E
  | .i32, .w32 => none

/-- A table opcode that must exist. -/
def opt (o : Option Nat) (what : String) : Enc Nat :=
  match o with
  | some c => pure c
  | none => fail s!"no such instruction: {what}"

/-- `0xFD` with a `u32` sub-opcode. -/
def simd (code : Nat) : Enc Unit := do byte 0xFD; u32 code "SIMD opcode"

/-! ## Instructions -/

/-- `br_on_cast` and its variants: `0xFB op flags label ht₁ ht₂`. -/
def brCast (op l : Nat) (r₁ r₂ : RefType Nat) : Enc Unit := do
  byte 0xFB; byte op; byte (castFlags r₁ r₂); u32 l "label"; heapType r₁.typ; heapType r₂.typ


mutual

/-- `instr`: one instruction. -/
def instr : BInstr → Enc Unit
  | .hinted h i => do
      let off := (← get).bytes.size
      modify fun o => { o with hints := o.hints.push (off, h) }
      instr i
  | .unreachable => byte 0x00
  | .nop => byte 0x01
  | .throw t => do byte 0x08; u32 t "tag index"
  | .throwRef => byte 0x0A
  | .contNew t => do byte 0xE0; u32 t
  | .contBind t₁ t₂ => do byte 0xE1; u32 t₁; u32 t₂
  | .suspend t => do byte 0xE2; u32 t "tag index"
  | .resume t on => do byte 0xE3; u32 t; resumeTable on
  | .resumeThrow t tag on => do byte 0xE4; u32 t; u32 tag "tag index"; resumeTable on
  | .resumeThrowRef t on => do byte 0xE5; u32 t; resumeTable on
  | .switch t tag => do byte 0xE6; u32 t; u32 tag "tag index"
  | .block _ ty body => do byte 0x02; blockType ty; instrs body; byte 0x0B
  | .loop _ ty body => do byte 0x03; blockType ty; instrs body; byte 0x0B
  | .if _ ty t e => do
      byte 0x04; blockType ty; instrs t
      unless e.isEmpty do byte 0x05; instrs e
      byte 0x0B
  | .tryTable _ ty cs body => do
      byte 0x1F; blockType ty; vec catchClause cs; instrs body; byte 0x0B
  | .try _ ty body cs ca => do
      byte 0x06; blockType ty; instrs body
      catches cs
      if let some b := ca then do byte 0x19; instrs b
      byte 0x0B
  | .br l => do byte 0x0C; u32 l "label"
  | .brIf l => do byte 0x0D; u32 l "label"
  | .brTable ls d => do byte 0x0E; vec (u32 · "label") ls; u32 d "label"
  | .brOnNull l => do byte 0xD5; u32 l "label"
  | .brOnNonNull l => do byte 0xD6; u32 l "label"
  | .brOnCast l r₁ r₂ => brCast 0x18 l r₁ r₂
  | .brOnCastFail l r₁ r₂ => brCast 0x19 l r₁ r₂
  | .brOnCastDescEq l r₁ r₂ => brCast 0x25 l r₁ r₂
  | .brOnCastDescEqFail l r₁ r₂ => brCast 0x26 l r₁ r₂
  | .return => byte 0x0F
  | .call f => do byte 0x10; u32 f "function index"
  | .callIndirect tb t => do byte 0x11; u32 t "type index"; u32 tb "table index"
  | .callRef t => do byte 0x14; u32 t "type index"
  | .returnCall f => do byte 0x12; u32 f "function index"
  | .returnCallRef t => do byte 0x15; u32 t "type index"
  | .returnCallIndirect tb t => do byte 0x13; u32 t "type index"; u32 tb "table index"
  | .drop => byte 0x1A
  | .select none => byte 0x1B
  | .select (some ts) => do byte 0x1C; vec valType ts
  | .localGet x => do byte 0x20; u32 x "local index"
  | .localSet x => do byte 0x21; u32 x "local index"
  | .localTee x => do byte 0x22; u32 x "local index"
  | .globalGet x => do byte 0x23; u32 x "global index"
  | .globalSet x => do byte 0x24; u32 x "global index"
  | .tableGet x => do byte 0x25; u32 x "table index"
  | .tableSet x => do byte 0x26; u32 x "table index"
  | .tableSize x => do byte 0xFC; byte 0x10; u32 x "table index"
  | .tableGrow x => do byte 0xFC; byte 0x0F; u32 x "table index"
  | .tableFill x => do byte 0xFC; byte 0x11; u32 x "table index"
  | .tableCopy a b => do byte 0xFC; byte 0x0E; u32 a "table index"; u32 b "table index"
  | .tableInit t e => do byte 0xFC; byte 0x0C; u32 e "element index"; u32 t "table index"
  | .elemDrop x => do byte 0xFC; byte 0x0D; u32 x "element index"
  | .load mem m t => do byte (loadCode t); memArg m mem
  | .loadS mem m t w s => do
      byte (← opt (loadSCode t w s) "i32.load32"); memArg m mem
  | .store mem m t => do byte (storeCode t); memArg m mem
  | .storeS mem m t w => do byte (← opt (storeSCode t w) "i32.store32"); memArg m mem
  | .atomic mem op m => do
      byte 0xFE; byte (← opt (Atomics.opcode? op) (Atomics.name op)); memArg m mem
  | .atomicFence => bytes [0xFE, 0x03, 0x00]
  | .memorySize x => do byte 0x3F; u32 x "memory index"
  | .memoryGrow x => do byte 0x40; u32 x "memory index"
  | .memoryFill x => do byte 0xFC; byte 0x0B; u32 x "memory index"
  | .memoryCopy a b => do byte 0xFC; byte 0x0A; u32 a "memory index"; u32 b "memory index"
  | .memoryInit mem d => do byte 0xFC; byte 0x08; u32 d "data index"; u32 mem "memory index"
  | .dataDrop x => do byte 0xFC; byte 0x09; u32 x "data index"
  | .const (.i32 b) => do byte 0x41; sN 32 (signedOf 32 b.toNat) "i32 constant"
  | .const (.i64 b) => do byte 0x42; sN 64 (signedOf 64 b.toNat) "i64 constant"
  | .const (.f32 b) => do byte 0x43; bytes (le 4 b.toNat)
  | .const (.f64 b) => do byte 0x44; bytes (le 8 b.toNat)
  | .unOp op => do
      match unOpCode op with
      | some (.inl c) => byte c
      | some (.inr c) => do byte 0xFC; byte c
      | none => fail "no such instruction: i32.extend32_s"
  | .binOp op => byte (binOpCode op)
  | .add128 => bytes [0xFC, 0x13]
  | .sub128 => bytes [0xFC, 0x14]
  | .mulWide .signed => bytes [0xFC, 0x15]
  | .mulWide .unsigned => bytes [0xFC, 0x16]
  | .i32WrapI64 => byte 0xA7
  | .i64ExtendI32 .signed => byte 0xAC
  | .i64ExtendI32 .unsigned => byte 0xAD
  | .f32DemoteF64 => byte 0xB6
  | .f64PromoteF32 => byte 0xBB
  | .externConvertAny => bytes [0xFB, 0x1B]
  | .anyConvertExtern => bytes [0xFB, 0x1A]
  | .refNull t => do byte 0xD0; heapType t
  | .refIsNull => byte 0xD1
  | .refFunc f => do byte 0xD2; u32 f "function index"
  | .refEq => byte 0xD3
  | .refAsNonNull => byte 0xD4
  | .refTest t => do bytes [0xFB, if t.nullable then 0x15 else 0x14]; heapType t.typ
  | .refCast t => do bytes [0xFB, if t.nullable then 0x17 else 0x16]; heapType t.typ
  | .refCastDescEq t => do bytes [0xFB, if t.nullable then 0x24 else 0x23]; heapType t.typ
  | .refGetDesc t => do bytes [0xFB, 0x22]; u32 t "type index"
  | .structNew t => do bytes [0xFB, 0x00]; u32 t "type index"
  | .structNewDefault t => do bytes [0xFB, 0x01]; u32 t "type index"
  | .structNewDesc t => do bytes [0xFB, 0x20]; u32 t "type index"
  | .structNewDefaultDesc t => do bytes [0xFB, 0x21]; u32 t "type index"
  | .structGet s t f => do
      bytes [0xFB, match s with | none => 0x02 | some .signed => 0x03 | some .unsigned => 0x04]
      u32 t "type index"; u32 f "field index"
  | .structSet t f => do bytes [0xFB, 0x05]; u32 t "type index"; u32 f "field index"
  | .arrayNew t => do bytes [0xFB, 0x06]; u32 t "type index"
  | .arrayNewDefault t => do bytes [0xFB, 0x07]; u32 t "type index"
  | .arrayNewFixed t n => do bytes [0xFB, 0x08]; u32 t "type index"; u32 n "array length"
  | .arrayNewData t d => do bytes [0xFB, 0x09]; u32 t "type index"; u32 d "data index"
  | .arrayNewElem t e => do bytes [0xFB, 0x0A]; u32 t "type index"; u32 e "element index"
  | .arrayGet s t => do
      bytes [0xFB, match s with | none => 0x0B | some .signed => 0x0C | some .unsigned => 0x0D]
      u32 t "type index"
  | .arraySet t => do bytes [0xFB, 0x0E]; u32 t "type index"
  | .arrayLen => bytes [0xFB, 0x0F]
  | .arrayFill t => do bytes [0xFB, 0x10]; u32 t "type index"
  | .arrayCopy a b => do bytes [0xFB, 0x11]; u32 a "type index"; u32 b "type index"
  | .arrayInitData t d => do bytes [0xFB, 0x12]; u32 t "type index"; u32 d "data index"
  | .arrayInitElem t e => do bytes [0xFB, 0x13]; u32 t "type index"; u32 e "element index"
  | .refI31 => bytes [0xFB, 0x1C]
  | .i31Get .signed => bytes [0xFB, 0x1D]
  | .i31Get .unsigned => bytes [0xFB, 0x1E]
  | .vecLoad mem op m => do simd (vecLoadCode op); memArg m mem
  | .vecLoadSplat mem w m => do
      simd (match w with | .i8 => 7 | .i16 => 8 | .i32 => 9 | .i64 => 10); memArg m mem
  | .vecStore mem m => do simd 11; memArg m mem
  | .vecConst v => do simd 12; v128 v "v128 constant"
  | .vecShuffle v => do
      simd 13; v128 v "shuffle lane list"
      unless v.toList.all (·.toNat < 32) do fail "shuffle lane index is not below 32"
  | .vecSplat s => simd (vecSplatCode s)
  | .vecExtract s sg lane => do
      simd (← opt (vecExtractCode s sg) "extract_lane"); laneIdx lane (laneCount s)
  | .vecReplace s lane => do simd (vecReplaceCode s); laneIdx lane (laneCount s)
  | .vecBitselect => simd 82
  | .vecTest op => do simd (← opt (vecTestCode op) "all_true on a float shape")
  | .vecLoadLane mem w m lane => do
      simd (match w with | .i8 => 84 | .i16 => 85 | .i32 => 86 | .i64 => 87)
      memArg m mem; laneIdx lane (laneWidthCount w)
  | .vecStoreLane mem w m lane => do
      simd (match w with | .i8 => 88 | .i16 => 89 | .i32 => 90 | .i64 => 91)
      memArg m mem; laneIdx lane (laneWidthCount w)
  | .vecBitmask s => do simd (← opt (vecBitmaskCode s) "bitmask on a float shape")
  | .vecShift op => do simd (← opt (vecShiftCode op) "shift on a float shape")
  | .vecUnOp op => do simd (← opt (vecUnOpCode op) "vector unary operator")
  | .vecBinOp op => do simd (← opt (vecBinOpCode op) "vector binary operator")
  | .vecTernOp op => do simd (← opt (vecTernOpCode op) "relaxed_laneselect on a float shape")

/-- A sequence of instructions. -/
def instrs : List BInstr → Enc Unit
  | [] => pure ()
  | i :: is => do instr i; instrs is

/-- Legacy `catch` clauses. -/
def catches : List (Nat × List BInstr) → Enc Unit
  | [] => pure ()
  | (t, b) :: cs => do byte 0x07; u32 t "tag index"; instrs b; catches cs

end

/-- `expr`: instructions and the terminating `end`. -/
def expr (e : List BInstr) : Enc Unit := do instrs e; byte 0x0B

/-- Run an encoder from an empty buffer. -/
def run (e : Enc Unit) : Except String Out := (e.run {}).map (·.2)

/-- The bytes of one instruction. -/
def instrBytes (i : BInstr) : Except String (List UInt8) :=
  (run (instr i)).map (·.bytes.toList)

end Silmaril.Wasm.Wax.Full.Binary
