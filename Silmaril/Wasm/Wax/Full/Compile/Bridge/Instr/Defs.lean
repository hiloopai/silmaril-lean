module

public import Silmaril.Wasm.Instructions
public import Silmaril.Wasm.Binary.Basic
public import Silmaril.Wasm.Binaryen.Exe.FloatEncode
public import Silmaril.Wasm.Wax.Full.Compile.Target.Instr.Defs

@[expose] public section

/-! # Wax full lowering, T7: bridge between Core types and instructions and the target

`Silmaril.Wasm.Instr` is the instruction syntax of the repository's Core 3.0 + SIMD
stack: the certified encoder `Binaryen.Exe.encodeModule?`, the decoder
`Binary.Core.Decode.decode?` and the validator `Validation.Check.validate?` all work on
it. `Target.BInstr` (`Full.Compile.Target`) is the binary instance of the Wax 0.3.0
target syntax, which also covers stack switching, wide arithmetic, threads, custom
descriptors, legacy exceptions and code-metadata hints.

This file gives the two conversions, each an executable function:

* `toTarget…` embeds Core syntax into the target syntax;
* `toCore…` projects target syntax onto Core syntax, and fails with a `NonRep` that
  names the construct when the target syntax has no Core counterpart.

`Bridge.Instr.Thms` proves that the two are inverse partial functions:
`toTargetInstr i = .ok t ↔ toCoreInstr t = .ok i`. Nothing is dropped or defaulted on
either side: every target construct is either mapped to exactly one Core construct or
reported.

## What does not cross the bridge

An instruction crosses when both syntaxes have it and it has an opcode. Rejected,
with the reason recorded in `NonRep`:

* **Post-3.0 target features** (`NonRep.feature`): stack switching (`cont.*`,
  `resume*`, `suspend`, `switch`, `cont`/`nocont` heap types, `cont` composite types),
  wide arithmetic, threads (atomics, `atomic.fence`, shared limits), custom descriptors
  (exact heap types, `descriptor`/`describes` clauses, the `*_desc` instructions),
  custom page sizes and legacy `try`/`catch`.
* **Hints** (`NonRep.hint`): a `hinted` node. Core syntax has no place for code
  metadata; a later layer carries hints beside the Core module.
* **Syntax without an opcode** (`NonRep.noOpcode`): both syntaxes can spell some
  operator/shape pairs that do not exist (`i32.extend32_s`, `i8x16.mul`, `i64x2.lt_u`,
  `f32x4.all_true`, an `i32.load32_s`, a Core `i64` pack size, …). They are rejected on
  both sides, so on real instructions the two conversions are exact inverses.
* **Range differences** (`NonRep.range`): target indices, offsets, limits, lanes and
  array lengths are `Nat`; Core's are bounded (`Fin (2^32)`, `Fin (2^64)`, a lane
  byte). A target value outside the Core range is rejected.
* **Alignment** (`NonRep.alignment`): Core stores the exponent, the target the byte
  count. The target count must be `2^a` with `a < 64`: an exponent of 64 or more has no
  `memarg` encoding (bit 6 of the alignment field flags a memory index). A Core
  exponent of 64 or more is rejected for the same reason.
* **Constants** (`NonRep.range`): a target `v128` immediate (`v128.const`) must have 16
  bytes; it is read little-endian, as the Core binary grammar reads it.
* **Type annotations** (`NonRep.annotation`): the target type syntax can carry
  parameter, field and type names. The binary instance never fills them (names live in
  the `name` section, which `Bridge.Module` carries); a filled one is rejected rather
  than dropped.
* **Multiple supertypes** (`NonRep.supertypes`): Core syntax admits a list of
  supertypes, the target (and the binary format) at most one.

Signedness, shapes and widths follow the opcode: `Bridge.Opcode.Thms` proves, against
the SpecTec-transcribed Core opcode tables (`Binary.Core.Opcodes`), that every
opcode-only target instruction projects to the Core instruction its opcode denotes.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

open Target

/-- Why a construct does not cross the bridge. The string names the construct. -/
inductive NonRep where
  /-- A post-3.0 feature of the target syntax. -/
  | feature (what : String)
  /-- A `hinted` instruction. -/
  | hint
  /-- Syntax that names no instruction (no opcode). -/
  | noOpcode (what : String)
  /-- A value outside the range of the other side's field. -/
  | range (what : String) (value : Nat)
  /-- A memory alignment that is not `2^a` with `a < 64`. -/
  | alignment (value : Nat)
  /-- A name annotation in the target type syntax. -/
  | annotation (what : String)
  /-- A Core subtype with more than one supertype. -/
  | supertypes (count : Nat)
  /-- A module-level mismatch (`Bridge.Module`). -/
  | layout (what : String)
  deriving Repr, DecidableEq, Inhabited

/-- The bridge's result type. -/
abbrev Res := Except NonRep

/-! ## Indices and bounded values -/

/-- A target index as a Core index. -/
def toCoreIdx {k : Wasm.IndexKind} (what : String) (n : Nat) : Res (Wasm.Idx k) :=
  if h : n < 2 ^ 32 then .ok ⟨⟨n, h⟩⟩ else .error (.range what n)

/-- A target value as a bounded Core value. -/
def toCoreFin {N : Nat} (what : String) (n : Nat) : Res (Fin N) :=
  if h : n < N then .ok ⟨n, h⟩ else .error (.range what n)

/-- An `Except` list map, by structural recursion (so that proofs can unfold it). -/
def mapRes {α β : Type} (f : α → Res β) : List α → Res (List β)
  | [] => .ok []
  | a :: as => do
    let b ← f a
    let bs ← mapRes f as
    .ok (b :: bs)

/-- `Option.map` in `Res`. -/
def optRes {α β : Type} (f : α → Res β) : Option α → Res (Option β)
  | none => .ok none
  | some a => do .ok (some (← f a))

/-! ## Types -/

def toTargetAbsHeap : Wasm.AbsHeapType → Target.HeapType Nat
  | .any => .any | .eq => .eq | .i31 => .i31 | .struct => .struct | .array => .array
  | .none => .none | .func => .func | .nofunc => .noFunc | .exn => .exn
  | .noexn => .noExn | .extern => .extern | .noextern => .noExtern

def toTargetHeap : Wasm.HeapType → Target.HeapType Nat
  | .abstract a => toTargetAbsHeap a
  | .typeIdx i => .type i.toNat

def toCoreHeap : Target.HeapType Nat → Res Wasm.HeapType
  | .any => .ok (.abstract .any) | .eq => .ok (.abstract .eq) | .i31 => .ok (.abstract .i31)
  | .struct => .ok (.abstract .struct) | .array => .ok (.abstract .array)
  | .none => .ok (.abstract .none) | .func => .ok (.abstract .func)
  | .noFunc => .ok (.abstract .nofunc) | .exn => .ok (.abstract .exn)
  | .noExn => .ok (.abstract .noexn) | .extern => .ok (.abstract .extern)
  | .noExtern => .ok (.abstract .noextern)
  | .cont => .error (.feature "cont heap type")
  | .noCont => .error (.feature "nocont heap type")
  | .exact _ => .error (.feature "exact heap type")
  | .type i => do .ok (.typeIdx (← toCoreIdx "type index" i))

def toTargetRef (r : Wasm.RefType) : Target.RefType Nat := ⟨r.nullable, toTargetHeap r.heap⟩

def toCoreRef (r : Target.RefType Nat) : Res Wasm.RefType := do
  .ok ⟨r.nullable, ← toCoreHeap r.typ⟩

def toTargetVal : Wasm.ValType → Target.BValType
  | .num (.int .i32) => .i32 | .num (.int .i64) => .i64
  | .num (.float .f32) => .f32 | .num (.float .f64) => .f64
  | .vec .v128 => .v128
  | .ref r => .ref (toTargetRef r)

def toCoreVal : Target.BValType → Res Wasm.ValType
  | .i32 => .ok (.num (.int .i32)) | .i64 => .ok (.num (.int .i64))
  | .f32 => .ok (.num (.float .f32)) | .f64 => .ok (.num (.float .f64))
  | .v128 => .ok (.vec .v128)
  | .ref r => do .ok (.ref (← toCoreRef r))
  | .alias a => nomatch a

def toTargetMut : Wasm.Mutability → Bool
  | .const => false | .var => true

def toCoreMut : Bool → Wasm.Mutability
  | false => .const | true => .var

def toTargetStorage : Wasm.StorageType → Target.BStorageType
  | .val t => .value (toTargetVal t)
  | .packed .i8 => .packed .i8
  | .packed .i16 => .packed .i16

def toCoreStorage : Target.BStorageType → Res Wasm.StorageType
  | .value t => do .ok (.val (← toCoreVal t))
  | .packed .i8 => .ok (.packed .i8)
  | .packed .i16 => .ok (.packed .i16)

def toTargetField (f : Wasm.FieldType) : Target.BFieldType :=
  ⟨toTargetMut f.mutability, toTargetStorage f.storage⟩

def toCoreField (f : Target.BFieldType) : Res Wasm.FieldType := do
  .ok ⟨toCoreMut f.mutable, ← toCoreStorage f.typ⟩

/-- An unannotated entry: its name annotation must be absent. -/
def unannotated {α : Type} (what : String) : Option String × α → Res α
  | (none, a) => .ok a
  | (some _, _) => .error (.annotation what)

def toTargetFunc (f : Wasm.FuncType) : Target.BFuncType :=
  ⟨(f.params.map fun t => (none, toTargetVal t)).toArray, (f.results.map toTargetVal).toArray⟩

def toCoreFunc (f : Target.BFuncType) : Res Wasm.FuncType := do
  let ps ← mapRes (fun p => do toCoreVal (← unannotated "parameter name" p)) f.params.toList
  let rs ← mapRes toCoreVal f.results.toList
  .ok ⟨ps, rs⟩

def toTargetComp : Wasm.CompositeType → Target.BCompType
  | .func f => .func (toTargetFunc f)
  | .struct fs => .struct (fs.map fun f => (none, toTargetField f)).toArray
  | .array f => .array (toTargetField f)

def toCoreComp : Target.BCompType → Res Wasm.CompositeType
  | .func f => do .ok (.func (← toCoreFunc f))
  | .struct fs => do
    .ok (.struct (← mapRes (fun p => do toCoreField (← unannotated "field name" p)) fs.toList))
  | .array f => do .ok (.array (← toCoreField f))
  | .cont _ => .error (.feature "cont composite type")

def toTargetSub (s : Wasm.SubType) : Res Target.BSubType :=
  match s.supertypes with
  | [] => .ok ⟨toTargetComp s.body, none, s.final_, none, none⟩
  | [x] => .ok ⟨toTargetComp s.body, some x.toNat, s.final_, none, none⟩
  | l => .error (.supertypes l.length)

def toCoreSub (s : Target.BSubType) : Res Wasm.SubType :=
  match s.descriptor, s.describes with
  | none, none => do
    let sup ← match s.supertype with
      | none => .ok []
      | some x => do .ok [← toCoreIdx "supertype index" x]
    .ok ⟨s.final, sup, ← toCoreComp s.typ⟩
  | some _, _ => .error (.feature "descriptor clause")
  | none, some _ => .error (.feature "describes clause")

def toTargetRec (r : Wasm.RecType) : Res Target.BRecType := do
  .ok (← mapRes (fun s => do .ok (none, ← toTargetSub s)) r.types).toArray

def toCoreRec (r : Target.BRecType) : Res Wasm.RecType := do
  .ok ⟨← mapRes (fun p => do toCoreSub (← unannotated "type name" p)) r.toList⟩

def toTargetAddr : Wasm.AddrType → Target.AddressType
  | .i32 => .i32 | .i64 => .i64

def toCoreAddr : Target.AddressType → Wasm.AddrType
  | .i32 => .i32 | .i64 => .i64

def toTargetLimits (a : Wasm.AddrType) (l : Wasm.Limits) : Target.Limits :=
  { min := l.min.val, max := l.max.map (·.val), addressType := toTargetAddr a }

/-- Target limits as Core limits and address type. -/
def toCoreLimits (l : Target.Limits) : Res (Wasm.AddrType × Wasm.Limits) :=
  if l.shared then .error (.feature "shared limits")
  else match l.pageSizeLog2 with
    | some _ => .error (.feature "custom page size")
    | none => do
      let mn ← toCoreFin "limit" l.min
      let mx ← optRes (toCoreFin "limit") l.max
      .ok (toCoreAddr l.addressType, ⟨mn, mx⟩)

def toTargetMem (m : Wasm.MemoryType) : Target.Limits := toTargetLimits m.address m.limits

def toCoreMem (l : Target.Limits) : Res Wasm.MemoryType := do
  let (a, l) ← toCoreLimits l
  .ok ⟨a, l⟩

def toTargetTableType (t : Wasm.TableType) : Target.TableType Nat :=
  ⟨toTargetLimits t.address t.limits, toTargetRef t.element⟩

def toCoreTableType (t : Target.TableType Nat) : Res Wasm.TableType := do
  let (a, l) ← toCoreLimits t.limits
  .ok ⟨a, l, ← toCoreRef t.reftype⟩

def toTargetGlobalType (g : Wasm.GlobalType) : Target.BGlobalType :=
  ⟨toTargetMut g.mutability, toTargetVal g.value⟩

def toCoreGlobalType (g : Target.BGlobalType) : Res Wasm.GlobalType := do
  .ok ⟨toCoreMut g.mutable, ← toCoreVal g.typ⟩

/-! ## Immediates -/

def toTargetBlockType : Wasm.BlockType → Option (Target.BlockType Target.Spelling.binary)
  | .empty => none
  | .value t => some (.valType (toTargetVal t))
  | .typeIdx i => some (.typeUse i.toNat)

def toCoreBlockType : Option (Target.BlockType Target.Spelling.binary) → Res Wasm.BlockType
  | none => .ok .empty
  | some (.valType t) => do .ok (.value (← toCoreVal t))
  | some (.typeUse i) => do .ok (.typeIdx (← toCoreIdx "type index" i))

def toTargetCatch : Wasm.Catch → Target.Catch Target.Spelling.binary
  | .catch_ t l => .catch t.toNat l.toNat
  | .catchRef t l => .catchRef t.toNat l.toNat
  | .catchAll l => .catchAll l.toNat
  | .catchAllRef l => .catchAllRef l.toNat

def toCoreCatch : Target.Catch Target.Spelling.binary → Res Wasm.Catch
  | .catch t l => do .ok (.catch_ (← toCoreIdx "tag index" t) (← toCoreIdx "label" l))
  | .catchRef t l => do .ok (.catchRef (← toCoreIdx "tag index" t) (← toCoreIdx "label" l))
  | .catchAll l => do .ok (.catchAll (← toCoreIdx "label" l))
  | .catchAllRef l => do .ok (.catchAllRef (← toCoreIdx "label" l))

/-- Core `memarg`: the alignment exponent must be below 64 (the field's bit 6 flags a
memory index), and the target writes `2 ^ align`. -/
def toTargetMemArg (a : Wasm.MemArg) : Res Target.MemArg :=
  if a.align.val < 64 then .ok ⟨a.offset.val, 2 ^ a.align.val⟩
  else .error (.alignment a.align.val)

def toCoreMemArg (m : Target.MemArg) : Res Wasm.MemArg := do
  let e := Nat.log2 m.align
  if h : m.align ≠ 0 ∧ 2 ^ e = m.align ∧ e < 64 then
    .ok ⟨⟨e, by omega⟩, ← toCoreFin "memory offset" m.offset⟩
  else .error (.alignment m.align)

/-- A `v128` immediate as its 16 little-endian bytes. -/
def toTargetV128 (b : BitVec 128) : ByteArray :=
  ⟨(Binaryen.Exe.encLE 16 b.toNat).toArray⟩

def toCoreV128 (v : ByteArray) : Res (BitVec 128) :=
  if v.size = 16 then .ok (BitVec.ofNat 128 (Binary.littleEndian v.data.toList))
  else .error (.range "v128 immediate size" v.size)

def toTargetLanes (ls : List Wasm.LaneIdx) : ByteArray :=
  ⟨(ls.map fun l => (⟨⟨l⟩⟩ : UInt8)).toArray⟩

def toCoreLanes (v : ByteArray) : List Wasm.LaneIdx :=
  v.data.toList.map fun b => b.toBitVec.toFin

/-! ## Operator tables -/

def toTargetSign : Wasm.Signedness → Target.Signage
  | .signed => .signed | .unsigned => .unsigned

def toCoreSign : Target.Signage → Wasm.Signedness
  | .signed => .signed | .unsigned => .unsigned

def toTargetIntKind : Wasm.IntType → Target.IntKind
  | .i32 => .i32 | .i64 => .i64

def toCoreIntKind : Target.IntKind → Wasm.IntType
  | .i32 => .i32 | .i64 => .i64

def toTargetFloatKind : Wasm.FloatType → Target.FloatKind
  | .f32 => .f32 | .f64 => .f64

def toCoreFloatKind : Target.FloatKind → Wasm.FloatType
  | .f32 => .f32 | .f64 => .f64

def intNumOp {I F : Type} : Wasm.IntType → I → Target.NumOp I F
  | .i32, op => .i32 op | .i64, op => .i64 op

def floatNumOp {I F : Type} : Wasm.FloatType → F → Target.NumOp I F
  | .f32, op => .f32 op | .f64, op => .f64 op

def toTargetIntBin : Wasm.IntBinOp → Target.IntBinOp
  | .add => .add | .sub => .sub | .mul => .mul
  | .div s => .div (toTargetSign s) | .rem s => .rem (toTargetSign s)
  | .and => .and | .or => .or | .xor => .xor | .shl => .shl
  | .shr s => .shr (toTargetSign s) | .rotl => .rotl | .rotr => .rotr

def toTargetIntRel : Wasm.IntRelOp → Target.IntBinOp
  | .eq => .eq | .ne => .ne
  | .lt s => .lt (toTargetSign s) | .gt s => .gt (toTargetSign s)
  | .le s => .le (toTargetSign s) | .ge s => .ge (toTargetSign s)

def toTargetFloatUn : Wasm.FloatUnOp → Target.FloatUnOp
  | .abs => .abs | .neg => .neg | .sqrt => .sqrt | .ceil => .ceil | .floor => .floor
  | .trunc => .trunc | .nearest => .nearest

def toTargetFloatBin : Wasm.FloatBinOp → Target.FloatBinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .min => .min
  | .max => .max | .copysign => .copySign

def toTargetFloatRel : Wasm.FloatRelOp → Target.FloatBinOp
  | .eq => .eq | .ne => .ne | .lt => .lt | .gt => .gt | .le => .le | .ge => .ge

/-- An integer binary operator: arithmetic or comparison. -/
def toCoreIntBin (t : Wasm.IntType) : Target.IntBinOp → Wasm.Instr
  | .add => .intBinOp t .add | .sub => .intBinOp t .sub | .mul => .intBinOp t .mul
  | .div s => .intBinOp t (.div (toCoreSign s)) | .rem s => .intBinOp t (.rem (toCoreSign s))
  | .and => .intBinOp t .and | .or => .intBinOp t .or | .xor => .intBinOp t .xor
  | .shl => .intBinOp t .shl | .shr s => .intBinOp t (.shr (toCoreSign s))
  | .rotl => .intBinOp t .rotl | .rotr => .intBinOp t .rotr
  | .eq => .intRelOp t .eq | .ne => .intRelOp t .ne
  | .lt s => .intRelOp t (.lt (toCoreSign s)) | .gt s => .intRelOp t (.gt (toCoreSign s))
  | .le s => .intRelOp t (.le (toCoreSign s)) | .ge s => .intRelOp t (.ge (toCoreSign s))

def toCoreFloatBin (t : Wasm.FloatType) : Target.FloatBinOp → Wasm.Instr
  | .add => .floatBinOp t .add | .sub => .floatBinOp t .sub | .mul => .floatBinOp t .mul
  | .div => .floatBinOp t .div | .min => .floatBinOp t .min | .max => .floatBinOp t .max
  | .copySign => .floatBinOp t .copysign
  | .eq => .floatRelOp t .eq | .ne => .floatRelOp t .ne | .lt => .floatRelOp t .lt
  | .gt => .floatRelOp t .gt | .le => .floatRelOp t .le | .ge => .floatRelOp t .ge

def toCoreBinOp : Target.NumOp Target.IntBinOp Target.FloatBinOp → Wasm.Instr
  | .i32 op => toCoreIntBin .i32 op | .i64 op => toCoreIntBin .i64 op
  | .f32 op => toCoreFloatBin .f32 op | .f64 op => toCoreFloatBin .f64 op

def toCoreIntUn (t : Wasm.IntType) : Target.IntUnOp → Res Wasm.Instr
  | .clz => .ok (.intUnOp t .clz) | .ctz => .ok (.intUnOp t .ctz)
  | .popcnt => .ok (.intUnOp t .popcnt) | .eqz => .ok (.intTestOp t .eqz)
  | .trunc f s => .ok (.convert (.trunc (toCoreFloatKind f) t (toCoreSign s)))
  | .truncSat f s => .ok (.convert (.truncSat (toCoreFloatKind f) t (toCoreSign s)))
  | .reinterpret => match t with
    | .i32 => .ok (.convert (.reinterpretInt .f32))
    | .i64 => .ok (.convert (.reinterpretInt .f64))
  | .extendS .w8 => .ok (.intUnOp t (.extend .i8))
  | .extendS .w16 => .ok (.intUnOp t (.extend .i16))
  | .extendS .w32 => match t with
    | .i32 => .error (.noOpcode "i32.extend32_s")
    | .i64 => .ok (.intUnOp .i64 (.extend .i32))

def toCoreFloatUn (t : Wasm.FloatType) : Target.FloatUnOp → Wasm.Instr
  | .neg => .floatUnOp t .neg | .abs => .floatUnOp t .abs | .ceil => .floatUnOp t .ceil
  | .floor => .floatUnOp t .floor | .trunc => .floatUnOp t .trunc
  | .nearest => .floatUnOp t .nearest | .sqrt => .floatUnOp t .sqrt
  | .convert i s => .convert (.convert (toCoreIntKind i) t (toCoreSign s))
  | .reinterpret => match t with
    | .f32 => .convert (.reinterpretFloat .i32)
    | .f64 => .convert (.reinterpretFloat .i64)

def toCoreUnOp : Target.NumOp Target.IntUnOp Target.FloatUnOp → Res Wasm.Instr
  | .i32 op => toCoreIntUn .i32 op | .i64 op => toCoreIntUn .i64 op
  | .f32 op => .ok (toCoreFloatUn .f32 op) | .f64 op => .ok (toCoreFloatUn .f64 op)

/-- Scalar conversions. -/
def toTargetConvert : Wasm.ConvertOp → Target.BInstr
  | .wrap => .i32WrapI64
  | .extend s => .i64ExtendI32 (toTargetSign s)
  | .trunc f t s => .unOp (intNumOp t (.trunc (toTargetFloatKind f) (toTargetSign s)))
  | .truncSat f t s => .unOp (intNumOp t (.truncSat (toTargetFloatKind f) (toTargetSign s)))
  | .convert i f s => .unOp (floatNumOp f (.convert (toTargetIntKind i) (toTargetSign s)))
  | .demote => .f32DemoteF64
  | .promote => .f64PromoteF32
  | .reinterpretInt .f32 => .unOp (.i32 .reinterpret)
  | .reinterpretInt .f64 => .unOp (.i64 .reinterpret)
  | .reinterpretFloat .i32 => .unOp (.f32 .reinterpret)
  | .reinterpretFloat .i64 => .unOp (.f64 .reinterpret)

def toTargetIntUn (t : Wasm.IntType) : Wasm.IntUnOp → Res Target.BInstr
  | .clz => .ok (.unOp (intNumOp t .clz)) | .ctz => .ok (.unOp (intNumOp t .ctz))
  | .popcnt => .ok (.unOp (intNumOp t .popcnt))
  | .extend .i8 => .ok (.unOp (intNumOp t (.extendS .w8)))
  | .extend .i16 => .ok (.unOp (intNumOp t (.extendS .w16)))
  | .extend .i32 => match t with
    | .i32 => .error (.noOpcode "i32.extend32_s")
    | .i64 => .ok (.unOp (.i64 (.extendS .w32)))
  | .extend .i64 => .error (.noOpcode "extend64_s")

/-! ### Vector shapes -/

def toTargetIntShape : Wasm.IntShape → Target.VecShape
  | .i8x16 => .i8x16 | .i16x8 => .i16x8 | .i32x4 => .i32x4 | .i64x2 => .i64x2

def toTargetFloatShape : Wasm.FloatShape → Target.VecShape
  | .f32x4 => .f32x4 | .f64x2 => .f64x2

def toTargetShape : Wasm.Shape → Target.VecShape
  | .int s => toTargetIntShape s | .float s => toTargetFloatShape s

def toCoreShape : Target.VecShape → Wasm.Shape
  | .i8x16 => .int .i8x16 | .i16x8 => .int .i16x8 | .i32x4 => .int .i32x4
  | .i64x2 => .int .i64x2 | .f32x4 => .float .f32x4 | .f64x2 => .float .f64x2

def floatShapeKind : Wasm.FloatShape → Target.FloatKind
  | .f32x4 => .f32 | .f64x2 => .f64

def kindFloatShape : Target.FloatKind → Wasm.FloatShape
  | .f32 => .f32x4 | .f64 => .f64x2

def toTargetLaneWidth : Wasm.PackSize → Target.LaneWidth
  | .i8 => .i8 | .i16 => .i16 | .i32 => .i32 | .i64 => .i64

def toCoreLaneWidth : Target.LaneWidth → Wasm.PackSize
  | .i8 => .i8 | .i16 => .i16 | .i32 => .i32 | .i64 => .i64

/-! ### Vector operators, target to Core -/

def toCoreHalf : Target.Half → Wasm.Half
  | .low => .low | .high => .high

def toCoreVecUn : Target.VecUnOp → Res Wasm.Instr
  | .neg s => .ok (match toCoreShape s with
      | .int s => .vecIntUnOp s .neg | .float s => .vecFloatUnOp s .neg)
  | .abs s => .ok (match toCoreShape s with
      | .int s => .vecIntUnOp s .abs | .float s => .vecFloatUnOp s .abs)
  | .sqrt f => .ok (.vecFloatUnOp (kindFloatShape f) .sqrt)
  | .not => .ok (.vecUnOp .not)
  | .truncSat .f32 s => .ok (.vecConvert (.float .f32x4) (.int .i32x4) (.truncSat (toCoreSign s) false))
  | .truncSat .f64 s => .ok (.vecConvert (.float .f64x2) (.int .i32x4) (.truncSat (toCoreSign s) true))
  | .convert .f32 s => .ok (.vecConvert (.int .i32x4) (.float .f32x4) (.convert none (toCoreSign s)))
  | .convert .f64 s => .ok (.vecConvert (.int .i32x4) (.float .f64x2) (.convert (some .low) (toCoreSign s)))
  | .extend h .w8 s => .ok (.vecConvert (.int .i8x16) (.int .i16x8) (.extend (toCoreHalf h) (toCoreSign s)))
  | .extend h .w16 s => .ok (.vecConvert (.int .i16x8) (.int .i32x4) (.extend (toCoreHalf h) (toCoreSign s)))
  | .extend h .w32 s => .ok (.vecConvert (.int .i32x4) (.int .i64x2) (.extend (toCoreHalf h) (toCoreSign s)))
  | .promote => .ok (.vecConvert (.float .f32x4) (.float .f64x2) .promoteLow)
  | .demote => .ok (.vecConvert (.float .f64x2) (.float .f32x4) .demoteZero)
  | .ceil f => .ok (.vecFloatUnOp (kindFloatShape f) .ceil)
  | .floor f => .ok (.vecFloatUnOp (kindFloatShape f) .floor)
  | .trunc f => .ok (.vecFloatUnOp (kindFloatShape f) .trunc)
  | .nearest f => .ok (.vecFloatUnOp (kindFloatShape f) .nearest)
  | .popcnt => .ok (.vecIntUnOp .i8x16 .popcnt)
  | .extAddPairwise s .i8 => .ok (.vecExtUnOp .i8x16 .i16x8 (.extaddPairwise (toCoreSign s)))
  | .extAddPairwise s .i16 => .ok (.vecExtUnOp .i16x8 .i32x4 (.extaddPairwise (toCoreSign s)))
  | .relaxedTrunc s =>
      .ok (.vecConvert (.float .f32x4) (.int .i32x4) (.relaxedTrunc (toCoreSign s) false))
  | .relaxedTruncZero s =>
      .ok (.vecConvert (.float .f64x2) (.int .i32x4) (.relaxedTrunc (toCoreSign s) true))

/-- Integer vector shapes from a small width. -/
def smallShape : Target.SmallInt → Wasm.IntShape
  | .i8 => .i8x16 | .i16 => .i16x8

def toCoreVecBin : Target.VecBinOp → Res Wasm.Instr
  | .add s => .ok (match toCoreShape s with
      | .int s => .vecIntBinOp s .add | .float s => .vecFloatBinOp s .add)
  | .sub s => .ok (match toCoreShape s with
      | .int s => .vecIntBinOp s .sub | .float s => .vecFloatBinOp s .sub)
  | .mul .i8x16 => .error (.noOpcode "i8x16.mul")
  | .mul s => .ok (match toCoreShape s with
      | .int s => .vecIntBinOp s .mul | .float s => .vecFloatBinOp s .mul)
  | .div f => .ok (.vecFloatBinOp (kindFloatShape f) .div)
  | .min sg s => minMax sg s .min .min
  | .max sg s => minMax sg s .max .max
  | .pmin f => .ok (.vecFloatBinOp (kindFloatShape f) .pmin)
  | .pmax f => .ok (.vecFloatBinOp (kindFloatShape f) .pmax)
  | .avgr w => .ok (.vecIntBinOp (smallShape w) .avgrU)
  | .q15MulrSat => .ok (.vecIntBinOp .i16x8 .q15mulrSatS)
  | .addSat sg w => .ok (.vecIntBinOp (smallShape w) (.addSat (toCoreSign sg)))
  | .subSat sg w => .ok (.vecIntBinOp (smallShape w) (.subSat (toCoreSign sg)))
  | .dot => .ok (.vecExtBinOp .i16x8 .i32x4 .dotS)
  | .eq s => .ok (match toCoreShape s with
      | .int s => .vecIntRelOp s .eq | .float s => .vecFloatRelOp s .eq)
  | .ne s => .ok (match toCoreShape s with
      | .int s => .vecIntRelOp s .ne | .float s => .vecFloatRelOp s .ne)
  | .lt sg s => cmp sg s .lt .lt
  | .gt sg s => cmp sg s .gt .gt
  | .le sg s => cmp sg s .le .le
  | .ge sg s => cmp sg s .ge .ge
  | .and => .ok (.vecBinOp .and) | .or => .ok (.vecBinOp .or) | .xor => .ok (.vecBinOp .xor)
  | .andNot => .ok (.vecBinOp .andnot)
  | .narrow sg .i8 => .ok (.vecNarrow .i16x8 .i8x16 (toCoreSign sg))
  | .narrow sg .i16 => .ok (.vecNarrow .i32x4 .i16x8 (toCoreSign sg))
  | .swizzle => .ok (.vecSwizzle .swizzle)
  | .extMulLow sg w => extMul .low sg w
  | .extMulHigh sg w => extMul .high sg w
  | .relaxedSwizzle => .ok (.vecSwizzle .relaxedSwizzle)
  | .relaxedMin s => relaxed s .relaxedMin
  | .relaxedMax s => relaxed s .relaxedMax
  | .relaxedQ15Mulr => .ok (.vecIntBinOp .i16x8 .relaxedQ15mulrS)
  | .relaxedDot => .ok (.vecExtBinOp .i8x16 .i16x8 .relaxedDotS)
where
  minMax (sg : Option Target.Signage) (s : Target.VecShape) (fi : Wasm.Signedness → Wasm.VecIntBinOp)
      (ff : Wasm.VecFloatBinOp) : Res Wasm.Instr :=
    match sg, toCoreShape s with
    | some _, .int .i64x2 => .error (.noOpcode "i64x2 min/max")
    | some g, .int s => .ok (.vecIntBinOp s (fi (toCoreSign g)))
    | none, .float s => .ok (.vecFloatBinOp s ff)
    | _, _ => .error (.noOpcode "vector min/max signedness")
  cmp (sg : Option Target.Signage) (s : Target.VecShape) (fi : Wasm.Signedness → Wasm.IntRelOp)
      (ff : Wasm.FloatRelOp) : Res Wasm.Instr :=
    match sg, toCoreShape s with
    | some .unsigned, .int .i64x2 => .error (.noOpcode "i64x2 unsigned comparison")
    | some g, .int s => .ok (.vecIntRelOp s (fi (toCoreSign g)))
    | none, .float s => .ok (.vecFloatRelOp s ff)
    | _, _ => .error (.noOpcode "vector comparison signedness")
  extMul (h : Wasm.Half) (sg : Target.Signage) : Target.NarrowWidth → Res Wasm.Instr
    | .w8 => .ok (.vecExtBinOp .i8x16 .i16x8 (.extmul h (toCoreSign sg)))
    | .w16 => .ok (.vecExtBinOp .i16x8 .i32x4 (.extmul h (toCoreSign sg)))
    | .w32 => .ok (.vecExtBinOp .i32x4 .i64x2 (.extmul h (toCoreSign sg)))
  relaxed (s : Target.VecShape) (op : Wasm.VecFloatBinOp) : Res Wasm.Instr :=
    match toCoreShape s with
    | .float s => .ok (.vecFloatBinOp s op)
    | .int _ => .error (.noOpcode "relaxed min/max on an integer shape")

def toCoreVecTern : Target.VecTernOp → Res Wasm.Instr
  | .relaxedMAdd f => .ok (.vecFloatTernOp (kindFloatShape f) .relaxedMadd)
  | .relaxedNMAdd f => .ok (.vecFloatTernOp (kindFloatShape f) .relaxedNmadd)
  | .relaxedLaneSelect s => match toCoreShape s with
    | .int s => .ok (.vecIntTernOp s .relaxedLaneSelect)
    | .float _ => .error (.noOpcode "relaxed_laneselect on a float shape")
  | .relaxedDotAdd => .ok (.vecExtTernOp .i8x16 .i32x4 .relaxedDotAddS)

def toCoreVecTest : Target.VecTestOp → Res Wasm.Instr
  | .anyTrue => .ok (.vecTestOp .anyTrue)
  | .allTrue s => match toCoreShape s with
    | .int s => .ok (.vecAllTrue s)
    | .float _ => .error (.noOpcode "all_true on a float shape")

def toCoreVecShift : Target.VecShiftOp → Res Wasm.Instr
  | .shl s => match toCoreShape s with
    | .int s => .ok (.vecShiftOp s .shl)
    | .float _ => .error (.noOpcode "shift on a float shape")
  | .shr sg s => match toCoreShape s with
    | .int s => .ok (.vecShiftOp s (.shr (toCoreSign sg)))
    | .float _ => .error (.noOpcode "shift on a float shape")

def toCoreVecBitmask (s : Target.VecShape) : Res Wasm.Instr :=
  match toCoreShape s with
  | .int s => .ok (.vecBitmask s)
  | .float _ => .error (.noOpcode "bitmask on a float shape")

def toCoreVecLoad : Target.VecLoadOp → Wasm.VecLoadOp
  | .load128 => .full | .load8x8S => .extend8x8 .signed | .load8x8U => .extend8x8 .unsigned
  | .load16x4S => .extend16x4 .signed | .load16x4U => .extend16x4 .unsigned
  | .load32x2S => .extend32x2 .signed | .load32x2U => .extend32x2 .unsigned
  | .load32Zero => .zero32 | .load64Zero => .zero64

/-! ### Vector operators, Core to target -/

def toTargetHalf : Wasm.Half → Target.Half
  | .low => .low | .high => .high

def intShapeSmall : Wasm.IntShape → Option Target.SmallInt
  | .i8x16 => some .i8 | .i16x8 => some .i16 | _ => none

def toTargetVecIntBin (s : Wasm.IntShape) : Wasm.VecIntBinOp → Res Target.BInstr
  | .add => .ok (.vecBinOp (.add (toTargetIntShape s)))
  | .sub => .ok (.vecBinOp (.sub (toTargetIntShape s)))
  | .mul => match s with
    | .i8x16 => .error (.noOpcode "i8x16.mul")
    | s => .ok (.vecBinOp (.mul (toTargetIntShape s)))
  | .addSat g => small fun w => .addSat (toTargetSign g) w
  | .subSat g => small fun w => .subSat (toTargetSign g) w
  | .avgrU => small .avgr
  | .q15mulrSatS => match s with
    | .i16x8 => .ok (.vecBinOp .q15MulrSat)
    | _ => .error (.noOpcode "q15mulr_sat_s shape")
  | .relaxedQ15mulrS => match s with
    | .i16x8 => .ok (.vecBinOp .relaxedQ15Mulr)
    | _ => .error (.noOpcode "relaxed_q15mulr_s shape")
  | .min g => match s with
    | .i64x2 => .error (.noOpcode "i64x2 min/max")
    | s => .ok (.vecBinOp (.min (some (toTargetSign g)) (toTargetIntShape s)))
  | .max g => match s with
    | .i64x2 => .error (.noOpcode "i64x2 min/max")
    | s => .ok (.vecBinOp (.max (some (toTargetSign g)) (toTargetIntShape s)))
where
  small (f : Target.SmallInt → Target.VecBinOp) : Res Target.BInstr :=
    match intShapeSmall s with
    | some w => .ok (.vecBinOp (f w))
    | none => .error (.noOpcode "saturating or rounding operator shape")

def toTargetVecFloatBin (s : Wasm.FloatShape) : Wasm.VecFloatBinOp → Target.BInstr
  | .add => .vecBinOp (.add (toTargetFloatShape s))
  | .sub => .vecBinOp (.sub (toTargetFloatShape s))
  | .mul => .vecBinOp (.mul (toTargetFloatShape s))
  | .div => .vecBinOp (.div (floatShapeKind s))
  | .min => .vecBinOp (.min none (toTargetFloatShape s))
  | .max => .vecBinOp (.max none (toTargetFloatShape s))
  | .pmin => .vecBinOp (.pmin (floatShapeKind s))
  | .pmax => .vecBinOp (.pmax (floatShapeKind s))
  | .relaxedMin => .vecBinOp (.relaxedMin (toTargetFloatShape s))
  | .relaxedMax => .vecBinOp (.relaxedMax (toTargetFloatShape s))

def toTargetVecIntRel (s : Wasm.IntShape) : Wasm.IntRelOp → Res Target.BInstr
  | .eq => .ok (.vecBinOp (.eq (toTargetIntShape s)))
  | .ne => .ok (.vecBinOp (.ne (toTargetIntShape s)))
  | .lt g => ord .lt g | .gt g => ord .gt g | .le g => ord .le g | .ge g => ord .ge g
where
  ord (f : Option Target.Signage → Target.VecShape → Target.VecBinOp) (g : Wasm.Signedness) : Res Target.BInstr :=
    match s, g with
    | .i64x2, .unsigned => .error (.noOpcode "i64x2 unsigned comparison")
    | s, g => .ok (.vecBinOp (f (some (toTargetSign g)) (toTargetIntShape s)))

def toTargetVecFloatRel (s : Wasm.FloatShape) : Wasm.FloatRelOp → Target.BInstr
  | .eq => .vecBinOp (.eq (toTargetFloatShape s))
  | .ne => .vecBinOp (.ne (toTargetFloatShape s))
  | .lt => .vecBinOp (.lt none (toTargetFloatShape s))
  | .gt => .vecBinOp (.gt none (toTargetFloatShape s))
  | .le => .vecBinOp (.le none (toTargetFloatShape s))
  | .ge => .vecBinOp (.ge none (toTargetFloatShape s))

def toTargetVecFloatUn (s : Wasm.FloatShape) : Wasm.FloatUnOp → Target.BInstr
  | .abs => .vecUnOp (.abs (toTargetFloatShape s))
  | .neg => .vecUnOp (.neg (toTargetFloatShape s))
  | .sqrt => .vecUnOp (.sqrt (floatShapeKind s))
  | .ceil => .vecUnOp (.ceil (floatShapeKind s))
  | .floor => .vecUnOp (.floor (floatShapeKind s))
  | .trunc => .vecUnOp (.trunc (floatShapeKind s))
  | .nearest => .vecUnOp (.nearest (floatShapeKind s))

def toTargetVecIntUn (s : Wasm.IntShape) : Wasm.VecIntUnOp → Res Target.BInstr
  | .abs => .ok (.vecUnOp (.abs (toTargetIntShape s)))
  | .neg => .ok (.vecUnOp (.neg (toTargetIntShape s)))
  | .popcnt => match s with
    | .i8x16 => .ok (.vecUnOp .popcnt)
    | _ => .error (.noOpcode "popcnt shape")

def toTargetVecExtUn (a b : Wasm.IntShape) (op : Wasm.VecExtUnOp) : Res Target.BInstr :=
  match op, a, b with
  | .extaddPairwise g, .i8x16, .i16x8 => .ok (.vecUnOp (.extAddPairwise (toTargetSign g) .i8))
  | .extaddPairwise g, .i16x8, .i32x4 => .ok (.vecUnOp (.extAddPairwise (toTargetSign g) .i16))
  | _, _, _ => .error (.noOpcode "extadd_pairwise shapes")

def toTargetVecExtBin (a b : Wasm.IntShape) : Wasm.VecExtBinOp → Res Target.BInstr
  | .extmul h g => match a, b with
    | .i8x16, .i16x8 => .ok (.vecBinOp (mul h (toTargetSign g) .w8))
    | .i16x8, .i32x4 => .ok (.vecBinOp (mul h (toTargetSign g) .w16))
    | .i32x4, .i64x2 => .ok (.vecBinOp (mul h (toTargetSign g) .w32))
    | _, _ => .error (.noOpcode "extmul shapes")
  | .dotS => match a, b with
    | .i16x8, .i32x4 => .ok (.vecBinOp .dot)
    | _, _ => .error (.noOpcode "dot shapes")
  | .relaxedDotS => match a, b with
    | .i8x16, .i16x8 => .ok (.vecBinOp .relaxedDot)
    | _, _ => .error (.noOpcode "relaxed_dot shapes")
where
  mul : Wasm.Half → Target.Signage → Target.NarrowWidth → Target.VecBinOp
    | .low, g, w => .extMulLow g w
    | .high, g, w => .extMulHigh g w

def toTargetVecExtTern (a b : Wasm.IntShape) (_ : Wasm.VecExtTernOp) : Res Target.BInstr :=
  match a, b with
  | .i8x16, .i32x4 => .ok (.vecTernOp .relaxedDotAdd)
  | _, _ => .error (.noOpcode "relaxed_dot_add shapes")

def toTargetVecNarrow (a b : Wasm.IntShape) (g : Wasm.Signedness) : Res Target.BInstr :=
  match a, b with
  | .i16x8, .i8x16 => .ok (.vecBinOp (.narrow (toTargetSign g) .i8))
  | .i32x4, .i16x8 => .ok (.vecBinOp (.narrow (toTargetSign g) .i16))
  | _, _ => .error (.noOpcode "narrow shapes")

def toTargetVecConvert (a b : Wasm.Shape) : Wasm.VecConvertOp → Res Target.BInstr
  | .extend h g => match a, b with
    | .int .i8x16, .int .i16x8 => .ok (.vecUnOp (.extend (toTargetHalf h) .w8 (toTargetSign g)))
    | .int .i16x8, .int .i32x4 => .ok (.vecUnOp (.extend (toTargetHalf h) .w16 (toTargetSign g)))
    | .int .i32x4, .int .i64x2 => .ok (.vecUnOp (.extend (toTargetHalf h) .w32 (toTargetSign g)))
    | _, _ => .error (.noOpcode "vector extend shapes")
  | .convert h g => match a, b, h with
    | .int .i32x4, .float .f32x4, none => .ok (.vecUnOp (.convert .f32 (toTargetSign g)))
    | .int .i32x4, .float .f64x2, some .low => .ok (.vecUnOp (.convert .f64 (toTargetSign g)))
    | _, _, _ => .error (.noOpcode "vector convert shapes")
  | .truncSat g z => match a, b, z with
    | .float .f32x4, .int .i32x4, false => .ok (.vecUnOp (.truncSat .f32 (toTargetSign g)))
    | .float .f64x2, .int .i32x4, true => .ok (.vecUnOp (.truncSat .f64 (toTargetSign g)))
    | _, _, _ => .error (.noOpcode "vector trunc_sat shapes")
  | .relaxedTrunc g z => match a, b, z with
    | .float .f32x4, .int .i32x4, false => .ok (.vecUnOp (.relaxedTrunc (toTargetSign g)))
    | .float .f64x2, .int .i32x4, true => .ok (.vecUnOp (.relaxedTruncZero (toTargetSign g)))
    | _, _, _ => .error (.noOpcode "vector relaxed_trunc shapes")
  | .demoteZero => match a, b with
    | .float .f64x2, .float .f32x4 => .ok (.vecUnOp .demote)
    | _, _ => .error (.noOpcode "demote shapes")
  | .promoteLow => match a, b with
    | .float .f32x4, .float .f64x2 => .ok (.vecUnOp .promote)
    | _, _ => .error (.noOpcode "promote shapes")

def toTargetVecLoad (op : Wasm.VecLoadOp) (x : Nat) (a : Target.MemArg) : Target.BInstr :=
  match op with
  | .full => .vecLoad x .load128 a
  | .extend8x8 .signed => .vecLoad x .load8x8S a
  | .extend8x8 .unsigned => .vecLoad x .load8x8U a
  | .extend16x4 .signed => .vecLoad x .load16x4S a
  | .extend16x4 .unsigned => .vecLoad x .load16x4U a
  | .extend32x2 .signed => .vecLoad x .load32x2S a
  | .extend32x2 .unsigned => .vecLoad x .load32x2U a
  | .splat w => .vecLoadSplat x (toTargetLaneWidth w) a
  | .zero32 => .vecLoad x .load32Zero a
  | .zero64 => .vecLoad x .load64Zero a

/-- Extract-lane signedness must match the shape: `i8x16`/`i16x8` have `_s`/`_u`, the
others none. -/
def extractHasOpcode : Target.VecShape → Option Target.Signage → Bool
  | .i8x16, some _ | .i16x8, some _ => true
  | .i32x4, none | .i64x2, none | .f32x4, none | .f64x2, none => true
  | _, _ => false

/-- Narrow scalar memory accesses: the access width of a value type. `i32.load32_*`,
`i32.store32` and any 64-bit pack size have no opcode. -/
def toTargetNarrow : Wasm.IntType → Wasm.PackSize → Res Target.NarrowWidth
  | .i32, .i8 => .ok .w8 | .i32, .i16 => .ok .w16
  | .i32, .i32 => .error (.noOpcode "i32 32-bit narrow access")
  | .i64, .i8 => .ok .w8 | .i64, .i16 => .ok .w16 | .i64, .i32 => .ok .w32
  | _, .i64 => .error (.noOpcode "64-bit pack size")

def toCoreNarrow : Target.IntKind → Target.NarrowWidth → Res Wasm.PackSize
  | .i32, .w8 => .ok .i8 | .i32, .w16 => .ok .i16
  | .i32, .w32 => .error (.noOpcode "i32 32-bit narrow access")
  | .i64, .w8 => .ok .i8 | .i64, .w16 => .ok .i16 | .i64, .w32 => .ok .i32

/-! ## Instructions -/

mutual

/-- Embed one Core instruction. -/
def toTargetInstr : Wasm.Instr → Res Target.BInstr
  | .nop => .ok .nop
  | .unreachable => .ok .unreachable
  | .drop => .ok .drop
  | .select ts => .ok (.select (ts.map (·.map toTargetVal)))
  | .block bt b => do .ok (.block () (toTargetBlockType bt) (← toTargetInstrs b))
  | .loop bt b => do .ok (.loop () (toTargetBlockType bt) (← toTargetInstrs b))
  | .if_ bt t e => do
    .ok (.if () (toTargetBlockType bt) (← toTargetInstrs t) (← toTargetInstrs e))
  | .br l => .ok (.br l.toNat)
  | .brIf l => .ok (.brIf l.toNat)
  | .brTable ls d => .ok (.brTable (ls.map (·.toNat)) d.toNat)
  | .brOnNull l => .ok (.brOnNull l.toNat)
  | .brOnNonNull l => .ok (.brOnNonNull l.toNat)
  | .brOnCast l a b => .ok (.brOnCast l.toNat (toTargetRef a) (toTargetRef b))
  | .brOnCastFail l a b => .ok (.brOnCastFail l.toNat (toTargetRef a) (toTargetRef b))
  | .call f => .ok (.call f.toNat)
  | .callRef t => .ok (.callRef t.toNat)
  | .callIndirect x t => .ok (.callIndirect x.toNat t.toNat)
  | .return_ => .ok .return
  | .returnCall f => .ok (.returnCall f.toNat)
  | .returnCallRef t => .ok (.returnCallRef t.toNat)
  | .returnCallIndirect x t => .ok (.returnCallIndirect x.toNat t.toNat)
  | .throw t => .ok (.throw t.toNat)
  | .throwRef => .ok .throwRef
  | .tryTable bt cs b => do
    .ok (.tryTable () (toTargetBlockType bt) (cs.map toTargetCatch) (← toTargetInstrs b))
  | .localGet x => .ok (.localGet x.toNat)
  | .localSet x => .ok (.localSet x.toNat)
  | .localTee x => .ok (.localTee x.toNat)
  | .globalGet x => .ok (.globalGet x.toNat)
  | .globalSet x => .ok (.globalSet x.toNat)
  | .tableGet x => .ok (.tableGet x.toNat)
  | .tableSet x => .ok (.tableSet x.toNat)
  | .tableSize x => .ok (.tableSize x.toNat)
  | .tableGrow x => .ok (.tableGrow x.toNat)
  | .tableFill x => .ok (.tableFill x.toNat)
  | .tableCopy x y => .ok (.tableCopy x.toNat y.toNat)
  | .tableInit x e => .ok (.tableInit x.toNat e.toNat)
  | .elemDrop e => .ok (.elemDrop e.toNat)
  | .intLoad t none x a => do
    .ok (.load x.toNat (← toTargetMemArg a) (match t with | .i32 => .i32 | .i64 => .i64))
  | .intLoad t (some (p, s)) x a => do
    let w ← toTargetNarrow t p
    .ok (.loadS x.toNat (← toTargetMemArg a) (toTargetIntKind t) w (toTargetSign s))
  | .floatLoad t x a => do
    .ok (.load x.toNat (← toTargetMemArg a) (match t with | .f32 => .f32 | .f64 => .f64))
  | .intStore t none x a => do
    .ok (.store x.toNat (← toTargetMemArg a) (match t with | .i32 => .i32 | .i64 => .i64))
  | .intStore t (some p) x a => do
    let w ← toTargetNarrow t p
    .ok (.storeS x.toNat (← toTargetMemArg a) (toTargetIntKind t) w)
  | .floatStore t x a => do
    .ok (.store x.toNat (← toTargetMemArg a) (match t with | .f32 => .f32 | .f64 => .f64))
  | .vecLoad op x a => do .ok (toTargetVecLoad op x.toNat (← toTargetMemArg a))
  | .vecLoadLane w x a l => do
    .ok (.vecLoadLane x.toNat (toTargetLaneWidth w) (← toTargetMemArg a) l.val)
  | .vecStore x a => do .ok (.vecStore x.toNat (← toTargetMemArg a))
  | .vecStoreLane w x a l => do
    .ok (.vecStoreLane x.toNat (toTargetLaneWidth w) (← toTargetMemArg a) l.val)
  | .memorySize x => .ok (.memorySize x.toNat)
  | .memoryGrow x => .ok (.memoryGrow x.toNat)
  | .memoryFill x => .ok (.memoryFill x.toNat)
  | .memoryCopy x y => .ok (.memoryCopy x.toNat y.toNat)
  | .memoryInit x d => .ok (.memoryInit x.toNat d.toNat)
  | .dataDrop d => .ok (.dataDrop d.toNat)
  | .refNull h => .ok (.refNull (toTargetHeap h))
  | .refIsNull => .ok .refIsNull
  | .refAsNonNull => .ok .refAsNonNull
  | .refEq => .ok .refEq
  | .refTest r => .ok (.refTest (toTargetRef r))
  | .refCast r => .ok (.refCast (toTargetRef r))
  | .refFunc f => .ok (.refFunc f.toNat)
  | .refI31 => .ok .refI31
  | .i31Get s => .ok (.i31Get (toTargetSign s))
  | .structNew t => .ok (.structNew t.toNat)
  | .structNewDefault t => .ok (.structNewDefault t.toNat)
  | .structGet s t f => .ok (.structGet (s.map toTargetSign) t.toNat f.toNat)
  | .structSet t f => .ok (.structSet t.toNat f.toNat)
  | .arrayNew t => .ok (.arrayNew t.toNat)
  | .arrayNewDefault t => .ok (.arrayNewDefault t.toNat)
  | .arrayNewFixed t n => .ok (.arrayNewFixed t.toNat n.val)
  | .arrayNewData t d => .ok (.arrayNewData t.toNat d.toNat)
  | .arrayNewElem t e => .ok (.arrayNewElem t.toNat e.toNat)
  | .arrayGet s t => .ok (.arrayGet (s.map toTargetSign) t.toNat)
  | .arraySet t => .ok (.arraySet t.toNat)
  | .arrayLen => .ok .arrayLen
  | .arrayFill t => .ok (.arrayFill t.toNat)
  | .arrayCopy t u => .ok (.arrayCopy t.toNat u.toNat)
  | .arrayInitData t d => .ok (.arrayInitData t.toNat d.toNat)
  | .arrayInitElem t e => .ok (.arrayInitElem t.toNat e.toNat)
  | .externConvertAny => .ok .externConvertAny
  | .anyConvertExtern => .ok .anyConvertExtern
  | .intConst .i32 b => .ok (.const (.i32 (UInt32.ofBitVec b)))
  | .intConst .i64 b => .ok (.const (.i64 (UInt64.ofBitVec b)))
  | .floatConst .f32 b => .ok (.const (.f32 (UInt32.ofBitVec b)))
  | .floatConst .f64 b => .ok (.const (.f64 (UInt64.ofBitVec b)))
  | .intUnOp t op => toTargetIntUn t op
  | .intBinOp t op => .ok (.binOp (intNumOp t (toTargetIntBin op)))
  | .intTestOp t .eqz => .ok (.unOp (intNumOp t .eqz))
  | .intRelOp t op => .ok (.binOp (intNumOp t (toTargetIntRel op)))
  | .floatUnOp t op => .ok (.unOp (floatNumOp t (toTargetFloatUn op)))
  | .floatBinOp t op => .ok (.binOp (floatNumOp t (toTargetFloatBin op)))
  | .floatRelOp t op => .ok (.binOp (floatNumOp t (toTargetFloatRel op)))
  | .convert op => .ok (toTargetConvert op)
  | .vecConst b => .ok (.vecConst (toTargetV128 b))
  | .vecUnOp .not => .ok (.vecUnOp .not)
  | .vecBinOp .and => .ok (.vecBinOp .and)
  | .vecBinOp .andnot => .ok (.vecBinOp .andNot)
  | .vecBinOp .or => .ok (.vecBinOp .or)
  | .vecBinOp .xor => .ok (.vecBinOp .xor)
  | .vecTernOp .bitselect => .ok .vecBitselect
  | .vecTestOp .anyTrue => .ok (.vecTest .anyTrue)
  | .vecIntUnOp s op => toTargetVecIntUn s op
  | .vecFloatUnOp s op => .ok (toTargetVecFloatUn s op)
  | .vecIntBinOp s op => toTargetVecIntBin s op
  | .vecFloatBinOp s op => .ok (toTargetVecFloatBin s op)
  | .vecIntTernOp s .relaxedLaneSelect => .ok (.vecTernOp (.relaxedLaneSelect (toTargetIntShape s)))
  | .vecFloatTernOp s .relaxedMadd => .ok (.vecTernOp (.relaxedMAdd (floatShapeKind s)))
  | .vecFloatTernOp s .relaxedNmadd => .ok (.vecTernOp (.relaxedNMAdd (floatShapeKind s)))
  | .vecAllTrue s => .ok (.vecTest (.allTrue (toTargetIntShape s)))
  | .vecIntRelOp s op => toTargetVecIntRel s op
  | .vecFloatRelOp s op => .ok (toTargetVecFloatRel s op)
  | .vecShiftOp s .shl => .ok (.vecShift (.shl (toTargetIntShape s)))
  | .vecShiftOp s (.shr g) => .ok (.vecShift (.shr (toTargetSign g) (toTargetIntShape s)))
  | .vecBitmask s => .ok (.vecBitmask (toTargetIntShape s))
  | .vecSwizzle .swizzle => .ok (.vecBinOp .swizzle)
  | .vecSwizzle .relaxedSwizzle => .ok (.vecBinOp .relaxedSwizzle)
  | .vecShuffle ls => .ok (.vecShuffle (toTargetLanes ls))
  | .vecExtUnOp a b op => toTargetVecExtUn a b op
  | .vecExtBinOp a b op => toTargetVecExtBin a b op
  | .vecExtTernOp a b op => toTargetVecExtTern a b op
  | .vecNarrow a b g => toTargetVecNarrow a b g
  | .vecConvert a b op => toTargetVecConvert a b op
  | .vecSplat s => .ok (.vecSplat (toTargetShape s))
  | .vecExtractLane s g l =>
    if extractHasOpcode (toTargetShape s) (g.map toTargetSign) then
      .ok (.vecExtract (toTargetShape s) (g.map toTargetSign) l.val)
    else .error (.noOpcode "extract_lane signedness")
  | .vecReplaceLane s l => .ok (.vecReplace (toTargetShape s) l.val)

/-- Embed a Core instruction sequence. -/
def toTargetInstrs : List Wasm.Instr → Res (List Target.BInstr)
  | [] => .ok []
  | i :: is => do .ok ((← toTargetInstr i) :: (← toTargetInstrs is))

end

/-- A target lane immediate as Core's lane byte. -/
def toCoreLane (l : Nat) : Res Wasm.LaneIdx := toCoreFin "lane index" l

mutual

/-- Project one target instruction onto Core syntax. -/
def toCoreInstr : Target.BInstr → Res Wasm.Instr
  | .block () bt b => do .ok (.block (← toCoreBlockType bt) (← toCoreInstrs b))
  | .loop () bt b => do .ok (.loop (← toCoreBlockType bt) (← toCoreInstrs b))
  | .if () bt t e => do
    .ok (.if_ (← toCoreBlockType bt) (← toCoreInstrs t) (← toCoreInstrs e))
  | .tryTable () bt cs b => do
    .ok (.tryTable (← toCoreBlockType bt) (← mapRes toCoreCatch cs) (← toCoreInstrs b))
  | .try .. => .error (.feature "legacy try")
  | .unreachable => .ok .unreachable
  | .nop => .ok .nop
  | .throw t => do .ok (.throw (← toCoreIdx "tag index" t))
  | .throwRef => .ok .throwRef
  | .contNew _ => .error (.feature "cont.new")
  | .contBind .. => .error (.feature "cont.bind")
  | .suspend _ => .error (.feature "suspend")
  | .resume .. => .error (.feature "resume")
  | .resumeThrow .. => .error (.feature "resume_throw")
  | .resumeThrowRef .. => .error (.feature "resume_throw_ref")
  | .switch .. => .error (.feature "switch")
  | .br l => do .ok (.br (← toCoreIdx "label" l))
  | .brIf l => do .ok (.brIf (← toCoreIdx "label" l))
  | .brTable ls d => do
    .ok (.brTable (← mapRes (toCoreIdx "label") ls) (← toCoreIdx "label" d))
  | .brOnNull l => do .ok (.brOnNull (← toCoreIdx "label" l))
  | .brOnNonNull l => do .ok (.brOnNonNull (← toCoreIdx "label" l))
  | .brOnCast l a b => do
    .ok (.brOnCast (← toCoreIdx "label" l) (← toCoreRef a) (← toCoreRef b))
  | .brOnCastFail l a b => do
    .ok (.brOnCastFail (← toCoreIdx "label" l) (← toCoreRef a) (← toCoreRef b))
  | .brOnCastDescEq .. => .error (.feature "br_on_cast_desc_eq")
  | .brOnCastDescEqFail .. => .error (.feature "br_on_cast_desc_eq_fail")
  | .return => .ok .return_
  | .call f => do .ok (.call (← toCoreIdx "function index" f))
  | .callRef t => do .ok (.callRef (← toCoreIdx "type index" t))
  | .callIndirect x t => do
    .ok (.callIndirect (← toCoreIdx "table index" x) (← toCoreIdx "type index" t))
  | .returnCall f => do .ok (.returnCall (← toCoreIdx "function index" f))
  | .returnCallRef t => do .ok (.returnCallRef (← toCoreIdx "type index" t))
  | .returnCallIndirect x t => do
    .ok (.returnCallIndirect (← toCoreIdx "table index" x) (← toCoreIdx "type index" t))
  | .drop => .ok .drop
  | .select ts => do .ok (.select (← optRes (mapRes toCoreVal) ts))
  | .localGet x => do .ok (.localGet (← toCoreIdx "local index" x))
  | .localSet x => do .ok (.localSet (← toCoreIdx "local index" x))
  | .localTee x => do .ok (.localTee (← toCoreIdx "local index" x))
  | .globalGet x => do .ok (.globalGet (← toCoreIdx "global index" x))
  | .globalSet x => do .ok (.globalSet (← toCoreIdx "global index" x))
  | .load x m t => do
    let x ← toCoreIdx "memory index" x
    let a ← toCoreMemArg m
    .ok (match t with
      | .i32 => .intLoad .i32 none x a | .i64 => .intLoad .i64 none x a
      | .f32 => .floatLoad .f32 x a | .f64 => .floatLoad .f64 x a)
  | .loadS x m t w s => do
    let x ← toCoreIdx "memory index" x
    let a ← toCoreMemArg m
    let p ← toCoreNarrow t w
    .ok (.intLoad (toCoreIntKind t) (some (p, toCoreSign s)) x a)
  | .store x m t => do
    let x ← toCoreIdx "memory index" x
    let a ← toCoreMemArg m
    .ok (match t with
      | .i32 => .intStore .i32 none x a | .i64 => .intStore .i64 none x a
      | .f32 => .floatStore .f32 x a | .f64 => .floatStore .f64 x a)
  | .storeS x m t w => do
    let x ← toCoreIdx "memory index" x
    let a ← toCoreMemArg m
    let p ← toCoreNarrow t w
    .ok (.intStore (toCoreIntKind t) (some p) x a)
  | .atomic .. => .error (.feature "atomic memory access")
  | .atomicFence => .error (.feature "atomic.fence")
  | .memorySize x => do .ok (.memorySize (← toCoreIdx "memory index" x))
  | .memoryGrow x => do .ok (.memoryGrow (← toCoreIdx "memory index" x))
  | .memoryFill x => do .ok (.memoryFill (← toCoreIdx "memory index" x))
  | .memoryCopy x y => do
    .ok (.memoryCopy (← toCoreIdx "memory index" x) (← toCoreIdx "memory index" y))
  | .memoryInit x d => do
    .ok (.memoryInit (← toCoreIdx "memory index" x) (← toCoreIdx "data index" d))
  | .dataDrop d => do .ok (.dataDrop (← toCoreIdx "data index" d))
  | .tableGet x => do .ok (.tableGet (← toCoreIdx "table index" x))
  | .tableSet x => do .ok (.tableSet (← toCoreIdx "table index" x))
  | .tableSize x => do .ok (.tableSize (← toCoreIdx "table index" x))
  | .tableGrow x => do .ok (.tableGrow (← toCoreIdx "table index" x))
  | .tableFill x => do .ok (.tableFill (← toCoreIdx "table index" x))
  | .tableCopy x y => do
    .ok (.tableCopy (← toCoreIdx "table index" x) (← toCoreIdx "table index" y))
  | .tableInit x e => do
    .ok (.tableInit (← toCoreIdx "table index" x) (← toCoreIdx "element index" e))
  | .elemDrop e => do .ok (.elemDrop (← toCoreIdx "element index" e))
  | .refNull h => do .ok (.refNull (← toCoreHeap h))
  | .refFunc f => do .ok (.refFunc (← toCoreIdx "function index" f))
  | .refIsNull => .ok .refIsNull
  | .refAsNonNull => .ok .refAsNonNull
  | .refEq => .ok .refEq
  | .refTest r => do .ok (.refTest (← toCoreRef r))
  | .refCast r => do .ok (.refCast (← toCoreRef r))
  | .refCastDescEq _ => .error (.feature "ref.cast_desc_eq")
  | .refGetDesc _ => .error (.feature "ref.get_desc")
  | .structNew t => do .ok (.structNew (← toCoreIdx "type index" t))
  | .structNewDefault t => do .ok (.structNewDefault (← toCoreIdx "type index" t))
  | .structNewDesc _ => .error (.feature "struct.new_desc")
  | .structNewDefaultDesc _ => .error (.feature "struct.new_default_desc")
  | .structGet s t f => do
    .ok (.structGet (s.map toCoreSign) (← toCoreIdx "type index" t)
      (← toCoreIdx "field index" f))
  | .structSet t f => do
    .ok (.structSet (← toCoreIdx "type index" t) (← toCoreIdx "field index" f))
  | .arrayNew t => do .ok (.arrayNew (← toCoreIdx "type index" t))
  | .arrayNewDefault t => do .ok (.arrayNewDefault (← toCoreIdx "type index" t))
  | .arrayNewFixed t n => do
    .ok (.arrayNewFixed (← toCoreIdx "type index" t) (← toCoreFin "array length" n))
  | .arrayNewData t d => do
    .ok (.arrayNewData (← toCoreIdx "type index" t) (← toCoreIdx "data index" d))
  | .arrayNewElem t e => do
    .ok (.arrayNewElem (← toCoreIdx "type index" t) (← toCoreIdx "element index" e))
  | .arrayGet s t => do .ok (.arrayGet (s.map toCoreSign) (← toCoreIdx "type index" t))
  | .arraySet t => do .ok (.arraySet (← toCoreIdx "type index" t))
  | .arrayLen => .ok .arrayLen
  | .arrayFill t => do .ok (.arrayFill (← toCoreIdx "type index" t))
  | .arrayCopy t u => do
    .ok (.arrayCopy (← toCoreIdx "type index" t) (← toCoreIdx "type index" u))
  | .arrayInitData t d => do
    .ok (.arrayInitData (← toCoreIdx "type index" t) (← toCoreIdx "data index" d))
  | .arrayInitElem t e => do
    .ok (.arrayInitElem (← toCoreIdx "type index" t) (← toCoreIdx "element index" e))
  | .refI31 => .ok .refI31
  | .i31Get s => .ok (.i31Get (toCoreSign s))
  | .const (.i32 b) => .ok (.intConst .i32 b.toBitVec)
  | .const (.i64 b) => .ok (.intConst .i64 b.toBitVec)
  | .const (.f32 b) => .ok (.floatConst .f32 b.toBitVec)
  | .const (.f64 b) => .ok (.floatConst .f64 b.toBitVec)
  | .binOp op => .ok (toCoreBinOp op)
  | .unOp op => toCoreUnOp op
  | .add128 => .error (.feature "i64.add128")
  | .sub128 => .error (.feature "i64.sub128")
  | .mulWide _ => .error (.feature "i64.mul_wide")
  | .vecConst v => do .ok (.vecConst (← toCoreV128 v))
  | .vecUnOp op => toCoreVecUn op
  | .vecBinOp op => toCoreVecBin op
  | .vecTest op => toCoreVecTest op
  | .vecShift op => toCoreVecShift op
  | .vecBitmask s => toCoreVecBitmask s
  | .vecTernOp op => toCoreVecTern op
  | .vecBitselect => .ok (.vecTernOp .bitselect)
  | .vecLoad x op m => do
    let x ← toCoreIdx "memory index" x
    let a ← toCoreMemArg m
    .ok (.vecLoad (toCoreVecLoad op) x a)
  | .vecStore x m => do
    let x ← toCoreIdx "memory index" x
    let a ← toCoreMemArg m
    .ok (.vecStore x a)
  | .vecLoadLane x w m l => do
    let x ← toCoreIdx "memory index" x
    let a ← toCoreMemArg m
    .ok (.vecLoadLane (toCoreLaneWidth w) x a (← toCoreLane l))
  | .vecStoreLane x w m l => do
    let x ← toCoreIdx "memory index" x
    let a ← toCoreMemArg m
    .ok (.vecStoreLane (toCoreLaneWidth w) x a (← toCoreLane l))
  | .vecLoadSplat x w m => do
    let x ← toCoreIdx "memory index" x
    let a ← toCoreMemArg m
    .ok (.vecLoad (.splat (toCoreLaneWidth w)) x a)
  | .vecExtract s g l =>
    if extractHasOpcode s g then do
      .ok (.vecExtractLane (toCoreShape s) (g.map toCoreSign) (← toCoreLane l))
    else .error (.noOpcode "extract_lane signedness")
  | .vecReplace s l => do .ok (.vecReplaceLane (toCoreShape s) (← toCoreLane l))
  | .vecSplat s => .ok (.vecSplat (toCoreShape s))
  | .vecShuffle v => .ok (.vecShuffle (toCoreLanes v))
  | .i32WrapI64 => .ok (.convert .wrap)
  | .i64ExtendI32 s => .ok (.convert (.extend (toCoreSign s)))
  | .f32DemoteF64 => .ok (.convert .demote)
  | .f64PromoteF32 => .ok (.convert .promote)
  | .externConvertAny => .ok .externConvertAny
  | .anyConvertExtern => .ok .anyConvertExtern
  | .hinted .. => .error .hint

/-- Project a target instruction sequence. -/
def toCoreInstrs : List Target.BInstr → Res (List Wasm.Instr)
  | [] => .ok []
  | i :: is => do .ok ((← toCoreInstr i) :: (← toCoreInstrs is))

end

end Silmaril.Wasm.Wax.Full.Bridge
