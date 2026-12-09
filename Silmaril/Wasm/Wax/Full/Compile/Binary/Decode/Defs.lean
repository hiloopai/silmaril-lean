module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Ops.Defs

@[expose] public section

/-! # Binary decoding of Wax target types and instructions

A reader for the binary encoding produced by `Full.Binary` (`Encode.Defs`), on the
binary instance `Target.Spelling.binary`. Its reference is the reader
`src/lib-wasm/wasm_parser.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/wasm_parser.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). It covers every family of the
extended target:

* stack switching: `cont` composite types and heap types, `0xE0`–`0xE6`;
* wide arithmetic: `0xFC 0x13`–`0x16`;
* threads: shared limits and the `0xFE` table of `Target.Atomics`;
* custom descriptors: exact heap types `0x62`, `describes`/`descriptor` clauses, and
  `0xFB 0x20`–`0x26`;
* custom page sizes and memory64 limits;
* legacy exception handling (`try`/`catch`/`catch_all`) next to `try_table`;
* SIMD and relaxed SIMD.

Branch and compilation hints are not in the instruction bytes. The caller supplies the
hints read from the `metadata.code.*` sections, and the decoder wraps the instruction
at each hint's offset in a `hinted` node. This inverts the encoder, which records a
`hinted` node's hints at the offset of its inner opcode.

**Decoding is not validation.** A successful decode means the bytes are well formed.
It says nothing about whether the module is valid: indices are not resolved and
operand types are not checked. Some byte sequences are well formed but invalid, and
the encoder refuses some of them (see `Decode.Thms`). This decoder accepts them:

* a lane index at or above the lane count;
* a `shuffle` lane index of 32 or more.

**Normalization.** The decoder sends each byte sequence to a single target value.
Re-encoding that value gives the encoder's canonical bytes. These differ from the
input only in the following cases:

* An LEB128 number that is not in its shortest form. Unsigned numbers are
  accepted in up to `⌈N/7⌉` bytes, as Core 3.0 §5.2.2 allows.
* A prefix sub-opcode (`0xFB`, `0xFC`, `0xFD`, `0xFE`) that is a non-minimal `u32`.
* A nullable abstract reference type written in long form, `0x63 ht`.
* An `if` with an explicit empty `else`.
* A `memarg` with bit 6 set and memory index 0.
* A final subtype without supertype written in long form, `0x4F 0x00`.
* A recursion group with one member written in long form, `0x4E 0x01`.

Names of types and parameters are `none`, since the binary format has no names in
these positions. They come from the `name` section, which is read separately.

`memory.init` and `table.init` hold their immediates in text order (`.memoryInit mem
data`, `.tableInit table elem`), as the target does. The wire order, segment first,
is read and swapped back.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

open Target

/-! ## Errors -/

/-- What went wrong. Every error is a malformed encoding, never a validation failure. -/
inductive ErrorKind where
  /-- The input ended inside `what`. -/
  | unexpectedEnd (what : String)
  /-- An LEB128 number of an `bits`-bit field has more than `⌈bits/7⌉` bytes. -/
  | lebTooLong (bits : Nat)
  /-- An LEB128 number does not fit its `bits`-bit field. -/
  | lebOutOfRange (bits : Nat)
  /-- An opcode (after the prefix byte `pre`, if any) that the target does not have. -/
  | unknownOpcode (pre : Option Nat) (code : Nat)
  /-- A value type, reference type or storage type byte that is not one. -/
  | badValType (b : Nat)
  /-- A heap type that is neither abstract, nor exact, nor a type index. -/
  | badHeapType (i : Int)
  /-- A composite type byte that is not `0x5D`–`0x60`. -/
  | badCompType (b : Nat)
  /-- A continuation type whose heap type is not a type index. -/
  | contNotTypeIndex
  /-- More than one declared supertype (not representable in the target). -/
  | tooManySupertypes (n : Nat)
  /-- A block type that is a negative `s33` other than a value type. -/
  | badBlockType (i : Int)
  /-- A mutability byte that is not 0 or 1. -/
  | badMutability (b : Nat)
  /-- A limits flag byte with reserved bits (bit 3 is only allowed for a memory). -/
  | badLimitsFlags (b : Nat)
  /-- A custom page size exponent above 64. -/
  | badPageSize (p : Nat)
  /-- A `memarg` alignment field of 128 or more. -/
  | badMemArgFlags (a : Nat)
  /-- A `br_on_cast` flags byte with reserved bits. -/
  | badCastFlags (b : Nat)
  /-- A `try_table` catch kind other than 0–3. -/
  | badCatchKind (b : Nat)
  /-- A resume table clause kind other than 0–1. -/
  | badOnClause (b : Nat)
  /-- The byte after `atomic.fence` is not the reserved `0x00`. -/
  | badFenceByte (b : Nat)
  /-- A block ended with `found` where `expected` was required. -/
  | badTerminator (found : Nat) (expected : String)
  /-- Legacy `delegate` (`0x18`), which the target does not represent. -/
  | delegate
  /-- A well-formed instruction the target syntax does not represent (legacy
  `rethrow`, `0x09`; upstream rejects it too). -/
  | outsideTarget (what : String)
  /-- A name that is not valid UTF-8. -/
  | badUtf8
  /-- A hint whose offset is not the start of a decoded instruction. -/
  | orphanHint (offset : Nat)
  /-- Bytes left after the item that should have filled the input. -/
  | trailingBytes (n : Nat)
  /-- The nesting is deeper than the input is long (unreachable on finite input). -/
  | outOfFuel
  -- Module structure (`Decode.Sections`, `Decode.Module`).
  /-- The module does not start with `\0asm`. -/
  | badMagic
  /-- The module's version is not 1. -/
  | badVersion
  /-- A section's payload of `size` bytes runs past the end of the module, which has
  `available` bytes left. -/
  | sectionOverrun (id size available : Nat)
  /-- A section id above 13. -/
  | unknownSection (id : Nat)
  /-- A non-custom section after a section that must follow it, or a repeated one;
  `previous` is the id of the last non-custom section before it. -/
  | sectionOrder (id previous : Nat)
  /-- A section's contents end before its declared size (`consumed < size`). -/
  | sectionSizeMismatch (id size consumed : Nat)
  /-- The function and code sections declare different numbers of entries. -/
  | functionCodeMismatch (functions bodies : Nat)
  /-- The data count section disagrees with the data section. -/
  | dataCountMismatch (count segments : Nat)
  /-- An export kind byte above 4. -/
  | badExternKind (b : Nat)
  /-- An import kind byte that is neither a kind (0–4, `0x20`) nor a group (`0x7E`, `0x7F`). -/
  | badImportKind (b : Nat)
  /-- A compact import group whose field-name position is not the empty name. -/
  | badImportGroupName
  /-- A tag attribute byte other than 0. -/
  | badTagAttribute (b : Nat)
  /-- An element segment flag above 7. -/
  | badElemFlags (b : Nat)
  /-- An element kind byte other than 0 (`funcref`). -/
  | badElemKind (b : Nat)
  /-- A data segment flag above 2. -/
  | badDataFlags (b : Nat)
  /-- A table entry starting with `0x40` not followed by the reserved `0x00`. -/
  | badTableInit (b : Nat)
  /-- More locals than the decoder accepts (`maxLocals`). -/
  | tooManyLocals (n : Nat)
  /-- A `metadata.code.*` section names a function that has no body. -/
  | hintFunction (index : Nat)
  /-- A `metadata.code.*` entry whose payload does not have its section's shape. -/
  | badHintPayload (sec : String)
  /-- A hint offset that is not the start of an instruction of the function's body. -/
  | hintOffset (function offset : Nat)
  /-- A `metadata.code.*` section repeated, or two hints of one section at one offset. -/
  | duplicateHint (sec : String)
  /-- A `name` section whose subsection framing is broken (`Binary.Names.readNameData`). -/
  | nameSection (message : String)
  /-- A `metadata.code.*` section after the code section (upstream rejects it too). -/
  | metadataAfterCode (sec : String)
  deriving Repr, DecidableEq, Inhabited

/-- An error and the input offset at which it was detected. -/
structure Error where
  offset : Nat
  kind : ErrorKind
  deriving Repr, DecidableEq, Inhabited

/-! ## The reader -/

/-- The reader state. `hints` holds the hints to attach, keyed by hint offset: the
instruction at `pos` has hint offset `origin + pos`. `matched` records the hint
offsets at which hints were attached. -/
structure Cursor where
  bytes : ByteArray
  pos : Nat := 0
  origin : Nat := 0
  hints : Array (Nat × Hints Nat) := #[]
  matched : Array Nat := #[]

abbrev Dec := StateT Cursor (Except Error)

def failAt {α : Type} (offset : Nat) (k : ErrorKind) : Dec α := throw ⟨offset, k⟩

def fail {α : Type} (k : ErrorKind) : Dec α := do failAt (← get).pos k

def pos : Dec Nat := return (← get).pos

def readByte (what : String) : Dec Nat := do
  let c ← get
  if h : c.pos < c.bytes.size then
    set { c with pos := c.pos + 1 }
    return c.bytes[c.pos].toNat
  else fail (.unexpectedEnd what)

def peekByte? : Dec (Option Nat) := do
  let c ← get
  return if h : c.pos < c.bytes.size then some c.bytes[c.pos].toNat else none

def readBytes (n : Nat) (what : String) : Dec ByteArray := do
  let c ← get
  if c.pos + n ≤ c.bytes.size then
    set { c with pos := c.pos + n }
    return c.bytes.extract c.pos (c.pos + n)
  else fail (.unexpectedEnd what)

/-- Unsigned LEB128 of an `N`-bit field: at most `⌈N/7⌉` bytes, value below `2 ^ N`
(the algorithm of `Binary.Core.Decode.readU`). -/
def readU (N : Nat) (what : String) : Dec Nat := do
  let start ← pos
  let rec go (shift fuel : Nat) : Dec Nat := do
    match fuel with
    | 0 => failAt start (.lebTooLong N)
    | fuel + 1 =>
      let b ← readByte what
      let v := b % 128 * 2 ^ shift
      if b < 128 then pure v else return v + (← go (shift + 7) fuel)
  let n ← go 0 ((N + 6) / 7)
  if n < 2 ^ N then pure n else failAt start (.lebOutOfRange N)

/-- Signed LEB128 of an `N`-bit field (the algorithm of `Binary.Core.Decode.readS`). -/
def readS (N : Nat) (what : String) : Dec Int := do
  let start ← pos
  let rec go (shift fuel : Nat) (acc : Int) : Dec Int := do
    match fuel with
    | 0 => failAt start (.lebTooLong N)
    | fuel + 1 =>
      let b ← readByte what
      let acc := acc + ((b % 128 : Nat) : Int) * 2 ^ shift
      if b < 128 then
        if b ≥ 64 then pure (acc - 2 ^ (shift + 7)) else pure acc
      else go (shift + 7) fuel acc
  let i ← go 0 ((N + 6) / 7) 0
  if -(2 ^ (N - 1) : Int) ≤ i ∧ i < 2 ^ (N - 1) then pure i
  else failAt start (.lebOutOfRange N)

def u32 (what : String := "index") : Dec Nat := readU 32 what
def u64 (what : String) : Dec Nat := readU 64 what

/-- `vec f`: a `u32` count, then the elements. -/
def vec {α : Type} (f : Dec α) (what : String) : Dec (List α) := do
  let n ← u32 s!"{what} count"
  let rec go : Nat → List α → Dec (List α)
    | 0, acc => pure acc.reverse
    | k + 1, acc => do go k ((← f) :: acc)
  go n []

/-- `name`: a UTF-8 string with its byte length. -/
def name : Dec String := do
  let n ← u32 "name length"
  let start ← pos
  let bs ← readBytes n "name"
  match String.fromUTF8? bs with
  | some s => pure s
  | none => failAt start .badUtf8

/-! ## Types -/

/-- The abstract heap type of a one-byte code (`0x68`–`0x75`). -/
def absHeapType? : Nat → Option (HeapType Nat)
  | 0x74 => some .noExn | 0x73 => some .noFunc | 0x72 => some .noExtern
  | 0x71 => some .none | 0x70 => some .func | 0x6F => some .extern
  | 0x6E => some .any | 0x6D => some .eq | 0x6C => some .i31
  | 0x6B => some .struct | 0x6A => some .array | 0x69 => some .exn
  | 0x68 => some .cont | 0x75 => some .noCont
  | _ => none

/-- `heaptype`: an `s33`. A non-negative value is a type index, `0x62` (as a byte) is
followed by the `u32` of an exact type, and the other negative values in `-64 ≤ i < 0`
are the abstract types, as in upstream's `heaptype`. -/
def heapType : Dec (HeapType Nat) := do
  let start ← pos
  let i ← readS 33 "heap type"
  if i ≥ 0 then return .type i.toNat
  if i = 0x62 - 128 then return .exact (← u32 "type index")
  match absHeapType? (i + 128).toNat with
  | some h => if i ≥ -64 then pure h else failAt start (.badHeapType i)
  | none => failAt start (.badHeapType i)

/-- `reftype` after its first byte `b`. -/
def refTypeAfter (start b : Nat) : Dec (RefType Nat) := do
  match b with
  | 0x63 => return ⟨true, ← heapType⟩
  | 0x64 => return ⟨false, ← heapType⟩
  | _ => match absHeapType? b with
    | some h => pure ⟨true, h⟩
    | none => failAt start (.badValType b)

def refType : Dec (RefType Nat) := do
  let start ← pos
  refTypeAfter start (← readByte "reference type")

/-- `valtype` after its first byte, a single byte as in upstream (not an LEB128). -/
def valTypeAfter (start b : Nat) : Dec BValType :=
  match b with
  | 0x7F => pure .i32 | 0x7E => pure .i64 | 0x7D => pure .f32 | 0x7C => pure .f64
  | 0x7B => pure .v128
  | _ => return .ref (← refTypeAfter start b)

def valType : Dec BValType := do
  let start ← pos
  valTypeAfter start (← readByte "value type")

def mutFlag : Dec Bool := do
  let start ← pos
  match ← readByte "mutability" with
  | 0 => pure false | 1 => pure true
  | b => failAt start (.badMutability b)

def storageType : Dec BStorageType := do
  let start ← pos
  match ← readByte "storage type" with
  | 0x78 => pure (.packed .i8)
  | 0x77 => pure (.packed .i16)
  | b => return .value (← valTypeAfter start b)

def fieldType : Dec BFieldType := do
  let t ← storageType
  return ⟨← mutFlag, t⟩

/-- `limits`. Flag bits: `max` 0x01, `shared` 0x02, `i64` 0x04, and, for a memory,
page size 0x08. -/
def limits (memory : Bool) : Dec Limits := do
  let start ← pos
  let flag ← readByte "limits"
  if flag ≥ (if memory then 16 else 8) then failAt start (.badLimitsFlags flag)
  let min ← u64 "limit"
  let max ← if flag % 2 = 1 then some <$> u64 "limit" else pure none
  let pageSizeLog2 ← if flag / 8 % 2 = 1 then do
      let p0 ← pos
      let p ← u32 "page size exponent"
      if p > 64 then failAt p0 (.badPageSize p) else pure (some p)
    else pure none
  return { min, max, pageSizeLog2,
           shared := flag / 2 % 2 = 1,
           addressType := if flag / 4 % 2 = 1 then .i64 else .i32 }

def globalType : Dec BGlobalType := do
  let t ← valType
  return ⟨← mutFlag, t⟩

def tableType : Dec (TableType Nat) := do
  let r ← refType
  return ⟨← limits false, r⟩

def funcType : Dec BFuncType := do
  let ps ← vec valType "parameter"
  let rs ← vec valType "result"
  return ⟨(ps.map fun p => (none, p)).toArray, rs.toArray⟩

def compTypeAfter (start b : Nat) : Dec BCompType := do
  match b with
  | 0x60 => return .func (← funcType)
  | 0x5F => return .struct ((← vec fieldType "field").map (fun f => (none, f))).toArray
  | 0x5E => return .array (← fieldType)
  | 0x5D =>
    let p ← pos
    match ← heapType with
    | .type i => pure (.cont i)
    | _ => failAt p .contNotTypeIndex
  | _ => failAt start (.badCompType b)

/-- `described_comptype` after its first byte: optional `0x4C x` (describes), optional
`0x4D x` (descriptor), then the composite type. -/
def describedAfter (start b : Nat) : Dec (Option Nat × Option Nat × BCompType) := do
  let (describes, b) ← if b = 0x4C then do
      let x ← u32 "type index"
      pure (some x, ← readByte "composite type")
    else pure (none, b)
  let (descriptor, b) ← if b = 0x4D then do
      let x ← u32 "type index"
      pure (some x, ← readByte "composite type")
    else pure (none, b)
  -- The composite type's byte is at `start`, or just before the cursor after a clause.
  let s ← pos
  let here := if describes.isSome || descriptor.isSome then s - 1 else start
  return (describes, descriptor, ← compTypeAfter here b)

def subTypeAfter (start b : Nat) : Dec BSubType := do
  if b = 0x50 ∨ b = 0x4F then
    let p ← pos
    let supers ← vec (u32 "type index") "supertype"
    let supertype ← match supers with
      | [] => pure none | [x] => pure (some x)
      | l => failAt p (.tooManySupertypes l.length)
    let s ← pos
    let (describes, descriptor, typ) ← describedAfter s (← readByte "composite type")
    return { typ, supertype, final := b = 0x4F, describes, descriptor }
  else
    let (describes, descriptor, typ) ← describedAfter start b
    return { typ, supertype := none, final := true, describes, descriptor }

def subType : Dec BSubType := do
  let start ← pos
  subTypeAfter start (← readByte "subtype")

/-- `rectype`: `0x4E` and a vector of subtypes, or a single subtype. -/
def recType : Dec BRecType := do
  let start ← pos
  let b ← readByte "recursion group"
  if b = 0x4E then return ((← vec subType "subtype").map (fun s => (none, s))).toArray
  else return #[(none, ← subTypeAfter start b)]

/-! ## Instruction immediates -/

/-- `memarg`: the alignment exponent, with bit 6 announcing an explicit memory index,
then the offset (`u64`). Returns the memory index and the argument. -/
def memArg : Dec (Nat × MemArg) := do
  let start ← pos
  let a ← u32 "alignment"
  if a ≥ 128 then failAt start (.badMemArgFlags a)
  let (mem, e) ← if a ≥ 64 then do pure (← u32 "memory index", a - 64) else pure (0, a)
  return (mem, ⟨← u64 "memory offset", 2 ^ e⟩)

/-- `blocktype`: `0x40`, a value type, or a non-negative `s33` type index. -/
def blockType : Dec (Option (BlockType Spelling.binary)) := do
  let start ← pos
  match ← peekByte? with
  | some 0x40 => let _ ← readByte "block type"; pure none
  | some b =>
    if 0x40 < b ∧ b < 0x80 then return some (.valType (← valType))
    let i ← readS 33 "block type"
    if i ≥ 0 then return some (.typeUse i.toNat) else failAt start (.badBlockType i)
  | none => fail (.unexpectedEnd "block type")

def onClause : Dec (OnClause Spelling.binary) := do
  let start ← pos
  match ← readByte "on clause" with
  | 0 => let t ← u32 "tag index"; return .onLabel t (← u32 "label")
  | 1 => return .onSwitch (← u32 "tag index")
  | b => failAt start (.badOnClause b)

def catchClause : Dec (Catch Spelling.binary) := do
  let start ← pos
  match ← readByte "catch clause" with
  | 0 => let t ← u32 "tag index"; return .catch t (← u32 "label")
  | 1 => let t ← u32 "tag index"; return .catchRef t (← u32 "label")
  | 2 => return .catchAll (← u32 "label")
  | 3 => return .catchAllRef (← u32 "label")
  | b => failAt start (.badCatchKind b)

/-- The `br_on_cast` flags byte: the nullability of the source and target types. -/
def castFlags : Dec (Bool × Bool) := do
  let start ← pos
  let f ← readByte "cast flags"
  if f ≥ 4 then failAt start (.badCastFlags f) else pure (f % 2 = 1, f / 2 = 1)

/-- A `br_on_cast` variant after its sub-opcode. -/
def brCast (k : Nat → RefType Nat → RefType Nat → BInstr) : Dec BInstr := do
  let (n₁, n₂) ← castFlags
  let l ← u32 "label"
  let h₁ ← heapType
  let h₂ ← heapType
  return k l ⟨n₁, h₁⟩ ⟨n₂, h₂⟩

def v128 (what : String) : Dec ByteArray := readBytes 16 what

def leValue (bs : ByteArray) : Nat := bs.toList.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- A lane index: a byte, unchecked (range checks are validation). -/
def lane : Dec Nat := readByte "lane index"

/-- A table lookup that must succeed, or `unknownOpcode`. -/
def lookup {α : Type} (start : Nat) (pre : Option Nat) (c : Nat) (o : Option α) : Dec α :=
  match o with
  | some x => pure x
  | none => failAt start (.unknownOpcode pre c)

/-! ## Instructions -/

/-- `0xFB` instructions (GC, casts, descriptors) after the sub-opcode `c`. -/
def gcInstr (start c : Nat) : Dec BInstr := do
  let ti := u32 "type index"
  match c with
  | 0x00 => return .structNew (← ti)
  | 0x01 => return .structNewDefault (← ti)
  | 0x02 => let t ← ti; return .structGet none t (← u32 "field index")
  | 0x03 => let t ← ti; return .structGet (some .signed) t (← u32 "field index")
  | 0x04 => let t ← ti; return .structGet (some .unsigned) t (← u32 "field index")
  | 0x05 => let t ← ti; return .structSet t (← u32 "field index")
  | 0x06 => return .arrayNew (← ti)
  | 0x07 => return .arrayNewDefault (← ti)
  | 0x08 => let t ← ti; return .arrayNewFixed t (← u32 "array length")
  | 0x09 => let t ← ti; return .arrayNewData t (← u32 "data index")
  | 0x0A => let t ← ti; return .arrayNewElem t (← u32 "element index")
  | 0x0B => return .arrayGet none (← ti)
  | 0x0C => return .arrayGet (some .signed) (← ti)
  | 0x0D => return .arrayGet (some .unsigned) (← ti)
  | 0x0E => return .arraySet (← ti)
  | 0x0F => pure .arrayLen
  | 0x10 => return .arrayFill (← ti)
  | 0x11 => let a ← ti; return .arrayCopy a (← ti)
  | 0x12 => let t ← ti; return .arrayInitData t (← u32 "data index")
  | 0x13 => let t ← ti; return .arrayInitElem t (← u32 "element index")
  | 0x14 => return .refTest ⟨false, ← heapType⟩
  | 0x15 => return .refTest ⟨true, ← heapType⟩
  | 0x16 => return .refCast ⟨false, ← heapType⟩
  | 0x17 => return .refCast ⟨true, ← heapType⟩
  | 0x18 => brCast fun l a b => .brOnCast l a b
  | 0x19 => brCast fun l a b => .brOnCastFail l a b
  | 0x1A => pure .anyConvertExtern
  | 0x1B => pure .externConvertAny
  | 0x1C => pure .refI31
  | 0x1D => pure (.i31Get .signed)
  | 0x1E => pure (.i31Get .unsigned)
  | 0x20 => return .structNewDesc (← ti)
  | 0x21 => return .structNewDefaultDesc (← ti)
  | 0x22 => return .refGetDesc (← ti)
  | 0x23 => return .refCastDescEq ⟨false, ← heapType⟩
  | 0x24 => return .refCastDescEq ⟨true, ← heapType⟩
  | 0x25 => brCast fun l a b => .brOnCastDescEq l a b
  | 0x26 => brCast fun l a b => .brOnCastDescEqFail l a b
  | _ => failAt start (.unknownOpcode (some 0xFB) c)

/-- `0xFC` instructions (saturating truncation, bulk memory and tables, wide
arithmetic) after the sub-opcode `c`. -/
def miscInstr (start c : Nat) : Dec BInstr := do
  match c with
  | 0x08 => let d ← u32 "data index"; return .memoryInit (← u32 "memory index") d
  | 0x09 => return .dataDrop (← u32 "data index")
  | 0x0A => let a ← u32 "memory index"; return .memoryCopy a (← u32 "memory index")
  | 0x0B => return .memoryFill (← u32 "memory index")
  | 0x0C => let e ← u32 "element index"; return .tableInit (← u32 "table index") e
  | 0x0D => return .elemDrop (← u32 "element index")
  | 0x0E => let a ← u32 "table index"; return .tableCopy a (← u32 "table index")
  | 0x0F => return .tableGrow (← u32 "table index")
  | 0x10 => return .tableSize (← u32 "table index")
  | 0x11 => return .tableFill (← u32 "table index")
  | 0x13 => pure .add128
  | 0x14 => pure .sub128
  | 0x15 => pure (.mulWide .signed)
  | 0x16 => pure (.mulWide .unsigned)
  | _ => return .unOp (← lookup start (some 0xFC) c (ofCode unOps unOpFC c))

/-- `0xFD` instructions (SIMD, relaxed SIMD) after the sub-opcode `c`. -/
def simdInstr (start c : Nat) : Dec BInstr := do
  let mem (k : Nat → MemArg → BInstr) : Dec BInstr := do
    let (x, m) ← memArg; pure (k x m)
  if let some op := ofCode VecLoadOp.all vecLoadCode? c then
    return ← mem fun x m => .vecLoad x op m
  if let some w := LaneWidth.all.find? (loadSplatCode · == c) then
    return ← mem fun x m => .vecLoadSplat x w m
  if let some w := LaneWidth.all.find? (loadLaneCode · == c) then
    let (x, m) ← memArg; return .vecLoadLane x w m (← lane)
  if let some w := LaneWidth.all.find? (storeLaneCode · == c) then
    let (x, m) ← memArg; return .vecStoreLane x w m (← lane)
  if c = 11 then return ← mem fun x m => .vecStore x m
  if c = 12 then return .vecConst (← v128 "v128 constant")
  if c = 13 then return .vecShuffle (← v128 "shuffle lane list")
  if c = 82 then return .vecBitselect
  if let some s := shapes.find? (vecSplatCode · == c) then return .vecSplat s
  if let some (s, g) := ofCode extractOps (fun p => vecExtractCode p.1 p.2) c then
    return .vecExtract s g (← lane)
  if let some s := shapes.find? (vecReplaceCode · == c) then return .vecReplace s (← lane)
  if let some op := ofCode VecTestOp.all vecTestCode c then return .vecTest op
  if let some s := ofCode shapes vecBitmaskCode c then return .vecBitmask s
  if let some op := ofCode VecShiftOp.all vecShiftCode c then return .vecShift op
  if let some op := ofCode VecUnOp.all vecUnOpCode c then return .vecUnOp op
  if let some op := ofCode VecBinOp.all vecBinOpCode c then return .vecBinOp op
  if let some op := ofCode VecTernOp.all vecTernOpCode c then return .vecTernOp op
  failAt start (.unknownOpcode (some 0xFD) c)

/-- `0xFE` instructions (threads) after the sub-opcode `c`. -/
def atomicInstr (start c : Nat) : Dec BInstr := do
  if c = 0x03 then
    let p ← pos
    let b ← readByte "atomic.fence reserved byte"
    return ← if b = 0 then pure .atomicFence else failAt p (.badFenceByte b)
  let op ← lookup start (some 0xFE) c (Atomics.ofOpcode? c)
  let (x, m) ← memArg
  return .atomic x op m

/-- An instruction without nested instruction sequences, after its opcode `op`. -/
def plainInstr (start op : Nat) : Dec BInstr := do
  let mem (k : Nat → MemArg → BInstr) : Dec BInstr := do
    let (x, m) ← memArg; pure (k x m)
  match op with
  | 0x00 => pure .unreachable
  | 0x01 => pure .nop
  | 0x08 => return .throw (← u32 "tag index")
  | 0x09 => failAt start (.outsideTarget "rethrow")
  | 0x0A => pure .throwRef
  | 0xE0 => return .contNew (← u32)
  | 0xE1 => let a ← u32; return .contBind a (← u32)
  | 0xE2 => return .suspend (← u32 "tag index")
  | 0xE3 => let t ← u32; return .resume t (← vec onClause "on clause")
  | 0xE4 =>
    let t ← u32; let tag ← u32 "tag index"
    return .resumeThrow t tag (← vec onClause "on clause")
  | 0xE5 => let t ← u32; return .resumeThrowRef t (← vec onClause "on clause")
  | 0xE6 => let t ← u32; return .switch t (← u32 "tag index")
  | 0x0C => return .br (← u32 "label")
  | 0x0D => return .brIf (← u32 "label")
  | 0x0E => let ls ← vec (u32 "label") "label"; return .brTable ls (← u32 "label")
  | 0x0F => pure .return
  | 0x10 => return .call (← u32 "function index")
  | 0x11 => let t ← u32 "type index"; return .callIndirect (← u32 "table index") t
  | 0x12 => return .returnCall (← u32 "function index")
  | 0x13 => let t ← u32 "type index"; return .returnCallIndirect (← u32 "table index") t
  | 0x14 => return .callRef (← u32 "type index")
  | 0x15 => return .returnCallRef (← u32 "type index")
  | 0x1A => pure .drop
  | 0x1B => pure (.select none)
  | 0x1C => return .select (some (← vec valType "select type"))
  | 0x20 => return .localGet (← u32 "local index")
  | 0x21 => return .localSet (← u32 "local index")
  | 0x22 => return .localTee (← u32 "local index")
  | 0x23 => return .globalGet (← u32 "global index")
  | 0x24 => return .globalSet (← u32 "global index")
  | 0x25 => return .tableGet (← u32 "table index")
  | 0x26 => return .tableSet (← u32 "table index")
  | 0x3F => return .memorySize (← u32 "memory index")
  | 0x40 => return .memoryGrow (← u32 "memory index")
  | 0x41 => return .const (.i32 (UInt32.ofInt (← readS 32 "i32 constant")))
  | 0x42 => return .const (.i64 (UInt64.ofInt (← readS 64 "i64 constant")))
  | 0x43 => return .const (.f32 (leValue (← readBytes 4 "f32 constant")).toUInt32)
  | 0x44 => return .const (.f64 (leValue (← readBytes 8 "f64 constant")).toUInt64)
  | 0xA7 => pure .i32WrapI64
  | 0xAC => pure (.i64ExtendI32 .signed)
  | 0xAD => pure (.i64ExtendI32 .unsigned)
  | 0xB6 => pure .f32DemoteF64
  | 0xBB => pure .f64PromoteF32
  | 0xD0 => return .refNull (← heapType)
  | 0xD1 => pure .refIsNull
  | 0xD2 => return .refFunc (← u32 "function index")
  | 0xD3 => pure .refEq
  | 0xD4 => pure .refAsNonNull
  | 0xD5 => return .brOnNull (← u32 "label")
  | 0xD6 => return .brOnNonNull (← u32 "label")
  | 0xFB => gcInstr start (← u32 "0xFB sub-opcode")
  | 0xFC => miscInstr start (← u32 "0xFC sub-opcode")
  | 0xFD => simdInstr start (← u32 "0xFD sub-opcode")
  | 0xFE => atomicInstr start (← u32 "0xFE sub-opcode")
  | _ =>
    if let some t := ofCode NumType.all (some ∘ loadCode) op then return ← mem (.load · · t)
    if let some t := ofCode NumType.all (some ∘ storeCode) op then
      return ← mem (.store · · t)
    if let some (t, w, s) := ofCode loadSOps (fun p => loadSCode p.1 p.2.1 p.2.2) op then
      return ← mem (.loadS · · t w s)
    if let some (t, w) := ofCode storeSOps (fun p => storeSCode p.1 p.2) op then
      return ← mem (.storeS · · t w)
    if let some o := ofCode unOps unOpByte op then return .unOp o
    if let some o := ofCode binOps (some ∘ binOpCode) op then return .binOp o
    failAt start (.unknownOpcode none op)

/-- The hints recorded at `off`, outermost first; marks the offset as matched. -/
def takeHints (off : Nat) : Dec (List (Hints Nat)) := do
  let c ← get
  let hs := c.hints.toList.filterMap fun (o, h) => if o = off then some h else none
  unless hs.isEmpty do set { c with matched := c.matched.push off }
  return hs

/-- Is `b` a byte that ends an instruction sequence (`end`, `else`, `catch`,
`catch_all`, `delegate`)? -/
def isTerminator (b : Nat) : Bool := b = 0x0B ∨ b = 0x05 ∨ b = 0x07 ∨ b = 0x19 ∨ b = 0x18

mutual

/-- One instruction, wrapped in the hints recorded at its offset. -/
def instr : Nat → Dec BInstr
  | 0 => fail .outOfFuel
  | fuel + 1 => do
    let start ← pos
    let hs ← takeHints ((← get).origin + start)
    let op ← readByte "opcode"
    let i ← match op with
      | 0x02 => do
        let ty ← blockType
        pure <| .block () ty (← body fuel "end")
      | 0x03 => do
        let ty ← blockType
        pure <| .loop () ty (← body fuel "end")
      | 0x04 => do
        let ty ← blockType
        let (t, term) ← seq fuel
        if term = 0x05 then pure <| .if () ty t (← body fuel "end")
        else if term = 0x0B then pure <| .if () ty t []
        else failAt ((← pos) - 1) (.badTerminator term "else or end")
      | 0x06 => do
        let ty ← blockType
        let (b, term) ← seq fuel
        let (cs, ca) ← handlers fuel term
        pure <| .try () ty b cs ca
      | 0x1F => do
        let ty ← blockType
        let cs ← vec catchClause "catch clause"
        pure <| .tryTable () ty cs (← body fuel "end")
      | _ => plainInstr start op
    return hs.foldr .hinted i

/-- Instructions up to a terminator; returns them and the terminator, consumed. The
terminator's offset is kept so that a misplaced one is reported where it is. -/
def seq : Nat → Dec (List BInstr × Nat)
  | 0 => fail .outOfFuel
  | fuel + 1 => do
    match ← peekByte? with
    | none => fail (.unexpectedEnd "instruction sequence")
    | some b =>
      if isTerminator b then
        if b = 0x18 then fail .delegate
        let _ ← readByte "terminator"
        return ([], b)
      let i ← instr fuel
      let (is, t) ← seq fuel
      return (i :: is, t)

/-- A sequence that must end with `end`. -/
def body : Nat → String → Dec (List BInstr)
  | 0, _ => fail .outOfFuel
  | fuel + 1, what => do
    let (is, t) ← seq fuel
    if t = 0x0B then pure is else failAt ((← pos) - 1) (.badTerminator t what)

/-- The handlers of a legacy `try`, given the terminator of the previous sequence:
`catch` clauses, then an optional `catch_all`, then `end`. -/
def handlers : Nat → Nat → Dec (List (Nat × List BInstr) × Option (List BInstr))
  | 0, _ => fail .outOfFuel
  | fuel + 1, term => do
    if term = 0x0B then return ([], none)
    if term = 0x19 then return ([], some (← body fuel "end"))
    if term = 0x07 then
      let tag ← u32 "tag index"
      let (b, t) ← seq fuel
      let (cs, ca) ← handlers fuel t
      return ((tag, b) :: cs, ca)
    failAt ((← pos) - 1) (.badTerminator term "catch, catch_all or end")

end

/-! ## Entry points -/

/-- Fuel for decoding the rest of the input: every instruction and every nesting
level consumes at least one byte. -/
def fuel : Dec Nat := do
  let c ← get
  return 4 * (c.bytes.size - c.pos) + 4

/-- `expr`: instructions and the final `end`. -/
def expr : Dec (List BInstr) := do body (← fuel) "end"

/-- Fail unless every hint was attached. The error offset is the hint offset. -/
def checkHints : Dec Unit := do
  let c ← get
  for (o, _) in c.hints do
    unless c.matched.contains o do failAt o (.orphanHint o)

/-- Run `d` on `bytes` with `hints` (offsets counted from `origin` bytes before the
start of `bytes`), requiring it to consume all the bytes and attach all the hints. -/
def run {α : Type} (d : Dec α) (bytes : ByteArray) (hints : Array (Nat × Hints Nat) := #[])
    (origin := 0) : Except Error α :=
  match (do let a ← d; checkHints; pure a).run { bytes, hints, origin } with
  | .ok (a, c) =>
    if c.pos = bytes.size then .ok a else .error ⟨c.pos, .trailingBytes (bytes.size - c.pos)⟩
  | .error e => .error e

/-- Instructions up to the end of the input, with no final `end`. -/
def instrsToEnd : Dec (List BInstr) := do
  let rec loop : Nat → List BInstr → Dec (List BInstr)
    | 0, _ => fail .outOfFuel
    | n + 1, acc => do
      if (← peekByte?).isNone then return acc.reverse
      loop n ((← instr (← fuel)) :: acc)
  loop ((← get).bytes.size + 1) []

/-- Instructions filling `bytes`, with no final `end`. A function body whose locals
vector takes `k` bytes has `origin = k`, which makes the hint offsets body-relative as
in the `metadata.code.*` sections. -/
def instrsOf (bytes : ByteArray) (hints : Array (Nat × Hints Nat) := #[]) (origin := 0) :
    Except Error (List BInstr) :=
  run instrsToEnd bytes hints origin

/-- An `expr` filling `bytes`, with hints as in `instrsOf`. -/
def exprOf (bytes : ByteArray) (hints : Array (Nat × Hints Nat) := #[]) (origin := 0) :
    Except Error (List BInstr) :=
  run expr bytes hints origin

end Silmaril.Wasm.Wax.Full.Binary.Decode
