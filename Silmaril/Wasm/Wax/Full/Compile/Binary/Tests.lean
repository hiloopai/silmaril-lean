module

import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs

/-! # Golden tests of the Wax target encoder

Each test encodes the instruction sequence of one function of
`tests/wax-full/encode/families.wat` and compares it with the bytes the reference
compiler (`wax` v0.3.0, release asset `wax-linux-x86_64`) writes for that function, as
printed by `tests/wax-full/encode/golden.py` (the body after its locals vector, without
the final `end`). The reference output also passes `wasm-tools validate --features all`.
One function per feature family: stack switching, wide arithmetic, threads, custom
descriptors, GC, exceptions (`try_table` and legacy `try`), SIMD with relaxed SIMD,
numeric and memory64 memory operations, and branch hints.

Indices of the fixture: types `$ft` 0, `$ct` 1, `$pt` 2, `$arr` 3, `$obj` 4, `$vt` 5,
and the reference compiler's block type 13; tags `$yield` 0, `$exn` 1; memories `$m` 0,
`$m64` 1; functions `$id` 0, …, `$hints` 9.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Tests

meta section

open Target

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

def enc (is : List BInstr) : String :=
  match run (instrs is) with
  | .ok o => hex o.bytes.toList
  | .error e => "error: " ++ e

def i32c (i : Int) : BInstr := .const (.i32 (UInt32.ofInt i))
def i64c (i : Int) : BInstr := .const (.i64 (UInt64.ofInt i))
def f32c (bits : UInt32) : BInstr := .const (.f32 bits)
def lg (x : Nat) : BInstr := .localGet x
def ref (null : Bool) (h : HeapType Nat) : RefType Nat := ⟨null, h⟩
def m (offset align : Nat) : MemArg := ⟨offset, align⟩
def v128 (l : List Nat) : ByteArray := ⟨(l.map Nat.toUInt8).toArray⟩
def le32 (l : List Nat) : List Nat := l.flatMap fun n => [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216]

/-- Stack switching: `resume` with an `on` clause, `cont.new`, `suspend`. -/
def switching : List BInstr :=
  [.block () (some (.typeUse 13))
      [i32c 7, lg 0, .resume 1 [.onLabel 0 0], .return],
   .drop, .drop, .refFunc 0, .contNew 1, .drop, i32c 1, .suspend 0]

#guard enc switching == "020d41072000e301010000000f0b1a1ad200e0011a4101e200"

/-- Wide arithmetic. -/
def wide : List BInstr :=
  [lg 0, lg 1, lg 2, lg 3, .add128, lg 2, lg 3, .sub128, .drop, .drop,
   lg 0, lg 1, .mulWide .signed, .drop, .drop, lg 0, lg 1, .mulWide .unsigned]

#guard enc wide == "2000200120022003fc1320022003fc141a1a20002001fc151a1a20002001fc16"

/-- Threads: read-modify-write, narrow compare-exchange, narrow store, fence,
notify, wait. -/
def atomics : List BInstr :=
  [lg 0, i32c 1, .atomic 0 (.rmw .add .i32 none) (m 0 4), .drop,
   lg 0, i64c 1, i64c 2, .atomic 0 (.rmw .cmpxchg .i64 (some .w16)) (m 8 2), .drop,
   lg 0, i32c 3, .atomic 0 (.store .i32 (some .w8)) (m 0 1),
   .atomicFence,
   lg 0, i32c 1, .atomic 0 .notify (m 0 4), .drop,
   lg 0, i32c 0, i64c (-1), .atomic 0 (.wait .i32) (m 0 4)]

#guard enc atomics ==
  "20004101fe1e02001a200042014202fe4d01081a20004103fe190000fe030020004101fe0002001a20004100427ffe010200"

/-- Custom descriptors: `struct.new_desc`, `ref.get_desc`, `ref.cast_desc_eq`. -/
def descriptors : List BInstr :=
  [i32c 1, lg 0, .structNewDesc 4, .refGetDesc 4, .drop,
   .refNull .none, lg 0, .refCastDescEq (ref true (.type 4))]

#guard enc descriptors == "41012000fb2004fb22041ad0712000fb2404"

/-- GC: packed field read, array store, fixed array, `br_on_cast`, i31. -/
def gc : List BInstr :=
  [i32c 1, i32c 2, .structNew 2, .structGet (some .signed) 2 1, .drop,
   lg 0, i32c 0, i64c (-5), .arraySet 3,
   i64c 1, i64c 2, .arrayNewFixed 3 2, .drop,
   .block () (some (.valType (.ref (ref false .i31))))
     [lg 1, .brOnCast 0 (ref true .any) (ref false .i31), .drop, i32c 0, .refI31],
   .drop, lg 1, .refCast (ref false .i31), .i31Get .unsigned]

#guard enc gc ==
  "41014102fb0002fb0302011a20004100427bfb0e0342014202fb0803021a02646c2001fb1801006e6c1a4100fb1c0b1a2001fb166cfb1e"

/-- Exceptions: `try_table` with a `catch` clause, and legacy `try`/`catch`/`catch_all`. -/
def exceptions : List BInstr :=
  [.block () (some (.valType .i32))
     [.tryTable () none [.catch 1 0] [i32c 4, .throw 1], .unreachable],
   .try () (some (.valType .i32)) [i32c 1] [(1, [])] (some [i32c 2]),
   .binOp (.i32 .add)]

#guard enc exceptions == "027f1f4001000100410408010b000b067f410107011941020b6a"

/-- SIMD and relaxed SIMD, with a load from the second (64-bit) memory. -/
def simd : List BInstr :=
  [.vecConst (v128 (le32 [1, 2, 3, 4])),
   i64c 0, .vecLoad 1 .load128 (m 16 16),
   .vecBinOp (.add .i32x4),
   f32c 0x3FC00000, .vecSplat .f32x4,
   f32c 0x40000000, .vecSplat .f32x4, f32c 0x40400000, .vecSplat .f32x4,
   .vecTernOp (.relaxedMAdd .f32),
   .vecShuffle (v128 [0, 17, 2, 19, 4, 21, 6, 23, 8, 25, 10, 27, 12, 29, 14, 31]),
   .vecExtract .i8x16 (some .unsigned) 3,
   .vecConst (v128 ((List.replicate 8 0) ++ List.replicate 8 255)),
   .vecTest (.allTrue .i32x4),
   .binOp (.i32 .add)]

#guard enc simd ==
  "fd0c010000000200000003000000040000004200fd00440110fdae01430000c03ffd134300000040fd134300004040fd13fd8502fd0d001102130415061708190a1b0c1d0e1ffd1603fd0c0000000000000000fffffffffffffffffda3016a"

/-- Saturating truncation, narrow store, narrow signed load from a 64-bit memory. -/
def numeric : List BInstr :=
  [lg 0, .const (.f64 0xC004000000000000), .unOp (.i32 (.truncSat .f64 .signed)),
   .i64ExtendI32 .unsigned, .storeS 0 (m 4 4) .i64 .w32,
   i64c 3, .loadS 1 (m 0 1) .i64 .w16 .signed, .unOp (.f64 (.convert .i64 .signed))]

#guard enc numeric == "20004400000000000004c0fc02ad3e0204420332400100b9"

/-- Branch hints on `br_if` (likely) and `if` (unlikely). -/
def hints : List BInstr :=
  [.block () none [lg 0, .hinted { branch := some true } (.brIf 0)],
   lg 0,
   .hinted { branch := some false } (.if () (some (.valType .i32)) [i32c 1] [i32c 2])]

#guard enc hints == "024020000d000b2000047f41010541020b"

-- The reference records the hints at body offsets 5 and 10, which count the
-- one-byte locals vector before the instructions.
#guard (run (instrs hints)).toOption.map (fun o => o.hints.toList.map (·.1 + 1)) == some [5, 10]

/-! ## Rejected encodings

Instructions that are representable but do not exist, and immediates that do not fit
their field, are errors rather than bytes. -/

def rejected (i : BInstr) : Bool := (instrBytes i).toOption.isNone

#guard rejected (.unOp (.i32 (.extendS .w32)))
#guard rejected (.vecTest (.allTrue .f32x4))
#guard rejected (.vecBinOp (.mul .i8x16))
#guard rejected (.vecBinOp (.lt (some .unsigned) .i64x2))
#guard rejected (.vecExtract .i32x4 (some .signed) 0)
#guard rejected (.vecExtract .i8x16 (some .signed) 16)
#guard rejected (.vecConst (v128 [1, 2, 3]))
#guard rejected (.vecShuffle (v128 (List.replicate 16 32)))
#guard rejected (.atomic 0 (.load .i32 (some .w32)) (m 0 4))
#guard rejected (.load 0 (m 0 3) .i32)
#guard rejected (.call (2 ^ 32))
#guard rejected (.load 0 (m (2 ^ 64) 4) .i64)

end

end Silmaril.Wasm.Wax.Full.Binary.Tests
