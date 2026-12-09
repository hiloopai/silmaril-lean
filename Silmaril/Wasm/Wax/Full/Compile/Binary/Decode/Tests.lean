module

import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Defs

/-! # Tests of the Wax target decoder

Checked readback laws against the T1 writers (`Full.Binary.Encode.Defs`):

* **Upstream bytes.** The function bodies that the reference compiler (`wax` v0.3.0)
  writes for `tests/wax-full/encode/families.wat`, recorded in `Full.Binary.Tests`,
  are decoded and then re-encoded to the same bytes. The branch-hint body also gets
  its hints back at body offsets 5 and 10.
* **Every operator.** Each operator of every enumerated family that the encoder
  accepts decodes to that same operator. Each atomic operation of the `0xFE` table
  does too.
* **Every instruction family.** Encoding, decoding with the recorded hints and
  re-encoding gives the same bytes and hints.
* **Every type form.** Sample types and limits decode back to themselves, up to the
  names that the binary format does not carry. The samples cover `cont`, exact
  references, descriptors, shared memories, custom page sizes and memory64.
* **Normalization.** Each non-canonical encoding listed in `Decode.Defs` decodes, and
  re-encoding it gives the canonical bytes.
* **Errors.** Malformed inputs are rejected with the expected error and offset.
  Inputs that are well formed but invalid are accepted.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.Tests

meta section

open Target

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhex (s : String) : ByteArray :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => (hexDigit a * 16 + hexDigit b).toUInt8 :: go rest
    | _ => []
  ⟨(go s.toList).toArray⟩

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

/-- Decode a hex instruction sequence and re-encode it. -/
def reenc (s : String) : String :=
  match instrsOf (unhex s) with
  | .ok is => match Binary.run (instrs is) with
    | .ok o => hex o.bytes.toList
    | .error e => "encode error: " ++ e
  | .error e => s!"decode error at {e.offset}: {repr e.kind}"

/-- Encode `is`, decode the bytes with the recorded hints, and re-encode: the bytes
and the hints must be the same. -/
def readback (is : List BInstr) : Bool :=
  match Binary.run (instrs is) with
  | .error _ => false
  | .ok o => match instrsOf ⟨o.bytes⟩ o.hints with
    | .error _ => false
    | .ok is' => match Binary.run (instrs is') with
      | .ok o' => o'.bytes == o.bytes && o'.hints.toList == o.hints.toList
      | .error _ => false

/-- Decode the encoding of one instruction and project it with `f`. -/
def roundOp {α : Type} (i : BInstr) (f : BInstr → Option α) : Option α :=
  match instrBytes i with
  | .ok bs => match instrsOf ⟨bs.toArray⟩ with
    | .ok [j] => f j
    | _ => none
  | .error _ => none

/-- `roundOp` gives `x` back, or the encoder refuses the instruction. -/
def backOr {α : Type} [BEq α] (i : BInstr) (f : BInstr → Option α) (x : α) : Bool :=
  (instrBytes i).toOption.isNone || roundOp i f == some x

/-! ## Upstream bytes -/

def goldens : List String :=
  ["020d41072000e301010000000f0b1a1ad200e0011a4101e200",
   "2000200120022003fc1320022003fc141a1a20002001fc151a1a20002001fc16",
   "20004101fe1e02001a200042014202fe4d01081a20004103fe190000fe030020004101fe0002001a20004100427ffe010200",
   "41012000fb2004fb22041ad0712000fb2404",
   "41014102fb0002fb0302011a20004100427bfb0e0342014202fb0803021a02646c2001fb1801006e6c1a4100fb1c0b1a2001fb166cfb1e",
   "027f1f4001000100410408010b000b067f410107011941020b6a",
   "fd0c010000000200000003000000040000004200fd00440110fdae01430000c03ffd134300000040fd134300004040fd13fd8502fd0d001102130415061708190a1b0c1d0e1ffd1603fd0c0000000000000000fffffffffffffffffda3016a",
   "20004400000000000004c0fc02ad3e0204420332400100b9",
   "024020000d000b2000047f41010541020b"]

#guard goldens.all fun g => reenc g == g

-- The reference records the hints of the last golden at body offsets 5 and 10,
-- counted from the start of the body with its one-byte locals vector (`origin = 1`).
def hintBody : String := "024020000d000b2000047f41010541020b"
def hintTable : Array (Nat × Hints Nat) :=
  #[(5, { branch := some true }), (10, { branch := some false })]

#guard match instrsOf (unhex hintBody) hintTable 1 with
  | .ok is => match Binary.run (instrs is) with
    | .ok o => hex o.bytes.toList == hintBody
        && o.hints.toList.map (fun (p : Nat × Hints Nat) => (p.1 + 1, p.2)) == hintTable.toList
    | .error _ => false
  | .error _ => false

-- A hint at an offset that is not an instruction start (inside `local.get 0`).
#guard match instrsOf (unhex hintBody) #[(4, ({} : Hints Nat))] 1 with
  | .error e => e == ({ offset := 4, kind := .orphanHint 4 } : Error)
  | .ok _ => false

-- Two hints on one instruction come back nested, outermost first.
#guard readback [.hinted { branch := some true } (.hinted { freq := some 3 } .nop)]
-- Hints on structured instructions and inside their bodies, with call targets.
#guard readback
  [.hinted { freq := some 1 } (.block () none [.hinted { branch := some false } (.brIf 0)]),
   .hinted { freq := some 2 } (.loop () none [.nop]),
   .hinted { branch := some true } (.if () none [.hinted { freq := some 4 } .nop] [.nop]),
   .hinted { freq := some 5 } (.try () none [.nop] [(0, [.hinted { freq := some 6 } .nop])]
     (some [.hinted { freq := some 7 } .nop])),
   .hinted { freq := some 8 } (.tryTable () none [] [.nop]),
   .hinted { targets := some [(3, 40), (7, 60)] } (.callRef 2)]

/-! ## Every operator -/

#guard unOps.all fun op => backOr (.unOp op) (fun | .unOp o => some o | _ => none) op
#guard binOps.all fun op => backOr (.binOp op) (fun | .binOp o => some o | _ => none) op
#guard VecUnOp.all.all fun op =>
  backOr (.vecUnOp op) (fun | .vecUnOp o => some o | _ => none) op
#guard VecBinOp.all.all fun op =>
  backOr (.vecBinOp op) (fun | .vecBinOp o => some o | _ => none) op
#guard VecTernOp.all.all fun op =>
  backOr (.vecTernOp op) (fun | .vecTernOp o => some o | _ => none) op
#guard VecTestOp.all.all fun op =>
  backOr (.vecTest op) (fun | .vecTest o => some o | _ => none) op
#guard VecShiftOp.all.all fun op =>
  backOr (.vecShift op) (fun | .vecShift o => some o | _ => none) op
#guard shapes.all fun s =>
  backOr (.vecBitmask s) (fun | .vecBitmask o => some o | _ => none) s
#guard shapes.all fun s => roundOp (.vecSplat s) (fun | .vecSplat o => some o | _ => none) == some s
#guard shapes.all fun s =>
  roundOp (.vecReplace s 1) (fun | .vecReplace o l => some (o, l) | _ => none) == some (s, 1)
#guard extractOps.all fun (s, g) =>
  backOr (.vecExtract s g 1) (fun | .vecExtract s' g' l => some (s', g', l) | _ => none) (s, g, 1)

-- The encoder accepts exactly the operators that have an opcode.
#guard (unOps.filter fun op => (instrBytes (.unOp op)).toOption.isSome).length == 55
#guard (VecBinOp.all.filter fun op => (instrBytes (.vecBinOp op)).toOption.isSome).length ==
  (VecBinOp.all.filter fun op => (vecBinOpCode op).isSome).length

/-- A memory argument with every field away from its default. -/
def ma : MemArg := ⟨70000, 8⟩

#guard VecLoadOp.all.all fun op =>
  roundOp (.vecLoad 1 op ma) (fun | .vecLoad x o m => some (x, o, m) | _ => none)
    == some (1, op, ma)
#guard LaneWidth.all.all fun w =>
  roundOp (.vecLoadSplat 2 w ma) (fun | .vecLoadSplat x o m => some (x, o, m) | _ => none)
    == some (2, w, ma)
#guard LaneWidth.all.all fun w =>
  roundOp (.vecLoadLane 0 w ma 1) (fun | .vecLoadLane x o m l => some (x, o, m, l) | _ => none)
    == some (0, w, ma, 1)
#guard LaneWidth.all.all fun w =>
  roundOp (.vecStoreLane 3 w ma 1)
    (fun | .vecStoreLane x o m l => some (x, o, m, l) | _ => none) == some (3, w, ma, 1)
#guard NumType.all.all fun t =>
  roundOp (.load 0 ma t) (fun | .load x m t' => some (x, m, t') | _ => none) == some (0, ma, t)
    && roundOp (.store 5 ma t) (fun | .store x m t' => some (x, m, t') | _ => none)
      == some (5, ma, t)
#guard loadSOps.all fun (t, w, s) =>
  backOr (.loadS 1 ma t w s)
    (fun | .loadS x m t' w' s' => some (x, m, t', w', s') | _ => none) (1, ma, t, w, s)
#guard storeSOps.all fun (t, w) =>
  backOr (.storeS 0 ma t w) (fun | .storeS x m t' w' => some (x, m, t', w') | _ => none)
    (0, ma, t, w)

-- Every atomic operation of the threads table, on memory 1.
#guard Atomics.table.all fun (_, op) =>
  roundOp (.atomic 1 op ma) (fun | .atomic x o m => some (x, o, m) | _ => none)
    == some (1, op, ma)
#guard readback [.atomicFence]


/-! ## Every instruction family

Families with index immediates, block structure and heap types, checked by
`readback`. Indices are chosen to need multi-byte LEB128. -/

def ht : List (HeapType Nat) :=
  [.func, .noFunc, .exn, .noExn, .cont, .noCont, .extern, .noExtern, .any, .eq, .i31,
   .struct, .array, .none, .type 0, .type 300, .exact 7, .exact 70000]

def rts : List (RefType Nat) := ht.flatMap fun h => [⟨true, h⟩, ⟨false, h⟩]

def vts : List BValType := [.i32, .i64, .f32, .f64, .v128] ++ rts.map .ref

#guard readback (ht.map .refNull)
#guard readback (rts.flatMap fun r => [.refTest r, .refCast r, .refCastDescEq r])
#guard readback (rts.flatMap fun r₁ => rts.map fun r₂ => .brOnCast 200 r₁ r₂)
#guard readback [.brOnCastFail 1 ⟨true, .any⟩ ⟨false, .exact 3⟩,
  .brOnCastDescEq 2 ⟨false, .type 4⟩ ⟨true, .exact 4⟩,
  .brOnCastDescEqFail 3 ⟨true, .type 4⟩ ⟨false, .exact 4⟩]
#guard readback [.select none, .select (some vts), .select (some [])]

-- Stack switching.
#guard readback [.contNew 300, .contBind 1 2, .suspend 3,
  .resume 1 [.onLabel 0 1, .onSwitch 2], .resumeThrow 1 2 [], .resumeThrowRef 5 [.onSwitch 9],
  .switch 1 2]
-- Wide arithmetic and conversions.
#guard readback [.add128, .sub128, .mulWide .signed, .mulWide .unsigned, .i32WrapI64,
  .i64ExtendI32 .signed, .i64ExtendI32 .unsigned, .f32DemoteF64, .f64PromoteF32,
  .externConvertAny, .anyConvertExtern, .refI31, .i31Get .signed, .i31Get .unsigned]
-- Constants at their boundaries, including signalling-NaN bit patterns.
#guard readback [.const (.i32 0), .const (.i32 0x7FFFFFFF), .const (.i32 0x80000000),
  .const (.i32 0xFFFFFFFF), .const (.i64 0x8000000000000000), .const (.i64 0xFFFFFFFFFFFFFFFF),
  .const (.f32 0x7FA00001), .const (.f64 0x7FF0000000000001), .const (.f64 0x8000000000000000)]
-- `memory.init` and `table.init` keep text order: the segment is written first.
#guard roundOp (.memoryInit 1 7) (fun | .memoryInit m d => some (m, d) | _ => none) == some (1, 7)
#guard roundOp (.tableInit 2 9) (fun | .tableInit t e => some (t, e) | _ => none) == some (2, 9)
#guard (instrBytes (.memoryInit 1 7)).toOption == some [0xFC, 0x08, 7, 1]
-- Variables, calls, tables, bulk memory.
#guard readback [.localGet 0, .localSet 128, .localTee 70000, .globalGet 1, .globalSet 2,
  .call 3, .callRef 4, .callIndirect 5 6, .returnCall 7, .returnCallRef 8,
  .returnCallIndirect 9 10, .tableGet 1, .tableSet 2, .tableSize 3, .tableGrow 4,
  .tableFill 5, .tableCopy 6 7, .tableInit 8 9, .elemDrop 10, .memorySize 1, .memoryGrow 2,
  .memoryFill 3, .memoryCopy 4 5, .memoryInit 6 7, .dataDrop 8, .refFunc 9, .refIsNull,
  .refAsNonNull, .refEq, .drop, .nop, .unreachable, .return, .throw 3, .throwRef,
  .br 1, .brIf 2, .brTable [0, 1, 300] 4, .brTable [] 0, .brOnNull 5, .brOnNonNull 6]
-- GC and custom descriptors.
#guard readback [.structNew 1, .structNewDefault 2, .structNewDesc 3, .structNewDefaultDesc 4,
  .structGet none 5 6, .structGet (some .signed) 5 6, .structGet (some .unsigned) 5 6,
  .structSet 7 8, .arrayNew 1, .arrayNewDefault 2, .arrayNewFixed 3 4, .arrayNewData 5 6,
  .arrayNewElem 7 8, .arrayGet none 1, .arrayGet (some .signed) 1,
  .arrayGet (some .unsigned) 1, .arraySet 2, .arrayLen, .arrayFill 3, .arrayCopy 4 5,
  .arrayInitData 6 7, .arrayInitElem 8 9, .refGetDesc 10]
-- SIMD immediates.
#guard readback [.vecConst ⟨(List.range 16).toArray.map Nat.toUInt8⟩,
  .vecShuffle ⟨(List.range 16).toArray.map fun i => (31 - i).toUInt8⟩, .vecBitselect]
/-- Blocks of every kind with every block type, nested. -/
def bts : List (Option (BlockType Spelling.binary)) :=
  [none, some (.typeUse 0), some (.typeUse 63), some (.typeUse 64), some (.typeUse 70000)]
  ++ vts.map fun v => some (.valType v)

#guard readback (bts.map fun t => .block () t [.loop () t [.br 0], .nop])
#guard readback (bts.map fun t => .if () t [.nop] [.unreachable])
#guard readback (bts.map fun t => .if () t [] [])
#guard readback (bts.map fun t => .tryTable () t
  [.catch 1 0, .catchRef 2 1, .catchAll 3, .catchAllRef 4] [.throw 1])
#guard readback [.try () none [.nop] [] none, .try () none [] [(0, [.nop]), (1, [])] none,
  .try () (some (.valType .i32)) [.nop] [(0, [])] (some [.unreachable]),
  .try () none [] [] (some []),
  .block () none [.try () none [.if () none [.br 1] [.br 0]] [(2, [.loop () none []])] none]]

/-! ## Every type form -/

/-- Drop the names that the binary format does not carry. -/
def unname (t : BRecType) : BRecType :=
  t.map fun (_, s) => (none, { s with typ := match s.typ with
    | .func f => .func { f with params := f.params.map fun (_, v) => (none, v) }
    | .struct fs => .struct (fs.map fun (_, f) => (none, f))
    | c => c })

def recBack (t : BRecType) : Bool :=
  match Binary.run (Binary.recType t) with
  | .ok o => (run recType ⟨o.bytes⟩).toOption == some (unname t)
  | .error _ => false

def fts : List BFieldType :=
  [⟨true, .packed .i8⟩, ⟨false, .packed .i16⟩] ++ vts.map fun v => ⟨true, .value v⟩

def subs : List BSubType :=
  [{ typ := .func ⟨vts.toArray.map ((some "p"), ·), vts.toArray⟩, supertype := none,
     final := true },
   { typ := .struct (fts.toArray.map (some "f", ·)), supertype := some 3, final := false },
   { typ := .array ⟨true, .packed .i8⟩, supertype := some 0, final := true },
   { typ := .cont 300, supertype := none, final := false },
   { typ := .struct #[], supertype := none, final := true, descriptor := some 5 },
   { typ := .struct #[], supertype := some 1, final := false, describes := some 4,
     descriptor := some 6 },
   { typ := .func ⟨#[], #[]⟩, supertype := none, final := true, describes := some 0 }]

#guard subs.all fun s => recBack #[(some "t", s)]
#guard recBack (subs.toArray.map (none, ·))
#guard recBack #[]

def limitsSamples : List Limits :=
  [{ min := 0, max := none }, { min := 1, max := some 2 },
   { min := 2 ^ 64 - 1, max := some (2 ^ 64 - 1), addressType := .i64 },
   { min := 1, max := some 1, shared := true },
   { min := 0, max := none, pageSizeLog2 := some 0 },
   { min := 3, max := some 9, addressType := .i64, pageSizeLog2 := some 16, shared := true }]

#guard limitsSamples.all fun l => match Binary.run (Binary.limits l) with
  | .ok o => (run (limits true) ⟨o.bytes⟩).toOption == some l
  | .error _ => false
#guard (limitsSamples.filter (·.pageSizeLog2.isNone)).all fun l =>
  rts.all fun r => match Binary.run (Binary.tableType ⟨l, r⟩) with
    | .ok o => (run tableType ⟨o.bytes⟩).toOption == some ⟨l, r⟩
    | .error _ => false
#guard vts.all fun v => [true, false].all fun m =>
  match Binary.run (Binary.globalType ⟨m, v⟩) with
  | .ok o => (run globalType ⟨o.bytes⟩).toOption == some ⟨m, v⟩
  | .error _ => false

/-! ## Normalization: non-canonical inputs re-encode canonically -/

-- `local.get 0` with its index padded to five bytes.
#guard reenc "208080808000" == "2000"
-- `i32.const -1` padded to five bytes.
#guard reenc "41ffffffff7f" == "417f"
-- A padded `0xFB` sub-opcode.
#guard reenc "fb80800001" == "fb0001"
-- `ref.null func` and `ref.null (exact 3)` with two-byte heap types.
#guard reenc "d0f07fd0e27f03" == "d070d06203"
-- A nullable abstract reference in long form (in a typed `select`).
#guard reenc "1c016370" == "1c0170"
-- An explicit empty `else`.
#guard reenc "0440050b" == "04400b"
-- `memarg` with bit 6 set and memory index 0.
#guard reenc "2842000a" == "28020a"
-- A final subtype without supertype in long form, and a one-member recursion group.
#guard (run recType (unhex "4f00600000")).toOption ==
  some #[(none, { typ := .func ⟨#[], #[]⟩, supertype := none, final := true })]
#guard ((run recType (unhex "4e01600000")).toOption.bind fun t =>
  (Binary.run (Binary.recType t)).toOption.map (hex ·.bytes.toList)) == some "600000"

/-! ## Errors -/

def errOf {α : Type} (r : Except Error α) : Option Error :=
  match r with | .ok _ => none | .error e => some e

def errIs (s : String) (offset : Nat) (k : ErrorKind) : Bool :=
  errOf (instrsOf (unhex s)) == some ⟨offset, k⟩

#guard errOf (instrsOf (unhex "")) == none
#guard errIs "41" 1 (.unexpectedEnd "i32 constant")
#guard errIs "ff" 0 (.unknownOpcode none 0xFF)
#guard errIs "fc12" 0 (.unknownOpcode (some 0xFC) 0x12)
#guard errIs "fb1f" 0 (.unknownOpcode (some 0xFB) 0x1F)
#guard errIs "fd9a01" 0 (.unknownOpcode (some 0xFD) 154)
#guard errIs "fe0700" 0 (.unknownOpcode (some 0xFE) 7)
#guard errIs "fe0301" 2 (.badFenceByte 1)
#guard errIs "20808080808000" 1 (.lebTooLong 32)
#guard errIs "208080808010" 1 (.lebOutOfRange 32)
#guard errIs "d040" 1 (.badHeapType (-64))
#guard errIs "d07f" 1 (.badHeapType (-1))
#guard errIs "fb180401006e6c" 2 (.badCastFlags 4)
#guard errIs "1f40010400" 3 (.badCatchKind 4)
#guard errIs "e3010102" 3 (.badOnClause 2)
#guard errIs "1c0140" 2 (.badValType 0x40)
#guard errIs "28800100" 1 (.badMemArgFlags 128)
#guard errIs "024000" 3 (.unexpectedEnd "instruction sequence")
#guard errIs "0240050b" 2 (.badTerminator 5 "end")
#guard errIs "06400118" 3 .delegate
#guard errIs "0640050b" 2 (.badTerminator 5 "catch, catch_all or end")
#guard errIs "0b" 0 (.unknownOpcode none 0x0B)
#guard errOf (exprOf (unhex "010b01")) == some ⟨2, .trailingBytes 1⟩
#guard errOf (exprOf (unhex "01")) == some ⟨1, .unexpectedEnd "instruction sequence"⟩
#guard errOf (run (limits false) (unhex "0800")) == some ⟨0, .badLimitsFlags 8⟩
#guard errOf (run (limits true) (unhex "10")) == some ⟨0, .badLimitsFlags 16⟩
#guard errOf (run (limits true) (unhex "080041")) == some ⟨2, .badPageSize 65⟩
#guard errOf (run recType (unhex "5d70")) == some ⟨1, .contNotTypeIndex⟩
#guard errOf (run recType (unhex "5f017802")) == some ⟨3, .badMutability 2⟩
#guard errOf (run recType (unhex "50020001600000")) == some ⟨1, .tooManySupertypes 2⟩
#guard errOf (run recType (unhex "61")) == some ⟨0, .badCompType 0x61⟩
#guard errOf (run name (unhex "01ff")) == some ⟨1, .badUtf8⟩
#guard (run name (unhex "03776178")).toOption == some "wax"

/-! ## Well formed but invalid: accepted -/

-- `i32x4.extract_lane 20`: the lane is out of range, which validation rejects. The
-- decoder accepts it, and the encoder refuses to write it back.
#guard (instrsOf (unhex "fd1b14")).toOption.isSome
#guard (instrBytes (.vecExtract .i32x4 none 20)).toOption.isNone
-- A shuffle lane of 32 or more.
#guard (instrsOf (unhex "fd0d20000000000000000000000000000000")).toOption.isSome
-- An undefined type index and an undefined local.
#guard (instrsOf (unhex "fb00ffffffff0f20ffffffff0f")).toOption.isSome

end

end Silmaril.Wasm.Wax.Full.Binary.Decode.Tests
