module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Defs

@[expose] public section

/-! # Wax full target validation: ordinary instructions with a fixed type

Bodies of an extended module mix Core instructions with extension instructions. Only
modules that use no post-3.0 proposal can be projected to `Silmaril.Wasm.Module` and
checked by the certified Core validator through T7. Every other body is checked here,
including its ordinary instructions.

`plainType? C i` gives the type `[t₁*] → [t₂*]` of every ordinary instruction whose type
does not depend on the operand stack: numeric operators and conversions, variables,
memory, tables, calls, references, casts, GC structs, arrays and `i31`, and the SIMD
memory, lane and test instructions. The rules are WebAssembly 3.0
(`3.3-validation.instructions`), with upstream ocsigen/wax `v0.3.0`'s additions:
- exact allocations under custom descriptors;
- `struct.new` rejected on a type with a descriptor;
- `ref.test`/`ref.cast` rejected on a continuation type.

Instructions whose type depends on the operand stack (`drop`, untyped `select`,
`ref.is_null`, `ref.as_non_null`, `extern.convert_any`, `any.convert_extern`,
`ref.get_desc`), on labels, or on local initialization are typed by the body checker
(`Validate.Body`).

`plainScope i` lists the instructions this table covers. On those, `none` means invalid.
The descriptor casts `ref.cast_desc_eq` and `br_on_cast_desc_eq*` are typed by the body
checker, because their label and descriptor operands interact. SIMD operator existence
(`vecBinExists`) is stated from the specification's instruction list; `ModuleTests`
compares it with the T1 encoder's acceptance on every operator.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

def numVal : NumType → BValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

def numBytes : NumType → Nat
  | .i32 | .f32 => 4 | .i64 | .f64 => 8

def floatVal : FloatKind → BValType
  | .f32 => .f32 | .f64 => .f64

/-- `storagetype` unpacked to a value type. -/
def unpack : BStorageType → BValType
  | .value t => t
  | .packed _ => .i32

def isPacked : BStorageType → Bool
  | .packed _ => true
  | .value _ => false

/-- A value type with a default value. -/
def defaultable : BValType → Bool
  | .ref r => r.nullable
  | _ => true

/-- Numeric or vector (not a reference). -/
def isNumVec : BValType → Bool
  | .ref _ => false
  | _ => true

/-- The smaller of two address types (`memory.copy`, `table.copy` length). -/
def minAddr : AddressType → AddressType → AddressType
  | .i64, .i64 => .i64
  | _, _ => .i32

/-- The memory argument of a plain access of `n` bytes to a memory of address type `a`:
the alignment is a power of two at most `n`, and the offset fits the address type. -/
def memArgOk (a : AddressType) (n : Nat) (m : MemArg) : Bool :=
  [1, 2, 4, 8, 16].contains m.align && decide (m.align ≤ n) && decide (m.offset < 2 ^ addrBits a)

def intUnType (t : IntKind) : IntUnOp → Option Sig
  | .clz | .ctz | .popcnt => some ([intVal t], [intVal t])
  | .eqz => some ([intVal t], [.i32])
  | .trunc f _ | .truncSat f _ => some ([floatVal f], [intVal t])
  | .reinterpret => some ([match t with | .i32 => .f32 | .i64 => .f64], [intVal t])
  | .extendS w => if narrowBytes w < intBytes t then some ([intVal t], [intVal t]) else none

def intBinType (t : IntKind) : IntBinOp → Sig
  | .eq | .ne | .lt _ | .gt _ | .le _ | .ge _ => ([intVal t, intVal t], [.i32])
  | _ => ([intVal t, intVal t], [intVal t])

def floatUnType (f : FloatKind) : FloatUnOp → Sig
  | .convert i _ => ([intVal i], [floatVal f])
  | .reinterpret => ([match f with | .f32 => .i32 | .f64 => .i64], [floatVal f])
  | _ => ([floatVal f], [floatVal f])

def floatBinType (f : FloatKind) : FloatBinOp → Sig
  | .eq | .ne | .lt | .gt | .le | .ge => ([floatVal f, floatVal f], [.i32])
  | _ => ([floatVal f, floatVal f], [floatVal f])

def constType : BConst → BValType
  | .i32 _ => .i32 | .i64 _ => .i64 | .f32 _ => .f32 | .f64 _ => .f64

def laneCount : VecShape → Nat
  | .i8x16 => 16 | .i16x8 => 8 | .i32x4 | .f32x4 => 4 | .i64x2 | .f64x2 => 2

def laneVal : VecShape → BValType
  | .i8x16 | .i16x8 | .i32x4 => .i32 | .i64x2 => .i64 | .f32x4 => .f32 | .f64x2 => .f64

def isIntShape : VecShape → Bool
  | .i8x16 | .i16x8 | .i32x4 | .i64x2 => true
  | _ => false

def laneWidthBytes : LaneWidth → Nat
  | .i8 => 1 | .i16 => 2 | .i32 => 4 | .i64 => 8

def vecLoadBytes : VecLoadOp → Nat
  | .load128 => 16 | .load32Zero => 4 | _ => 8

/-! ### SIMD operators that exist (WebAssembly 3.0 SIMD and relaxed SIMD) -/

def isFloatShape (s : VecShape) : Bool := !isIntShape s

/-- Integer shapes other than `i64x2`. -/
def isSmallIntShape : VecShape → Bool
  | .i8x16 | .i16x8 | .i32x4 => true
  | _ => false

/-- A comparison or `min`/`max` with optional signedness: integer shapes take a sign,
float shapes do not. `i64x2` has only the signed comparisons and no `min`/`max`. -/
def signedShapeOk (minMax : Bool) (sg : Option Signage) (s : VecShape) : Bool :=
  match sg, s with
  | none, s => isFloatShape s
  | some _, .i64x2 => !minMax && sg == some .signed
  | some _, s => isSmallIntShape s

def vecBinExists : VecBinOp → Bool
  | .mul s => s != .i8x16
  | .min sg s | .max sg s => signedShapeOk true sg s
  | .lt sg s | .gt sg s | .le sg s | .ge sg s => signedShapeOk false sg s
  | .relaxedMin s | .relaxedMax s => isFloatShape s
  | _ => true

def vecUnExists : VecUnOp → Bool := fun _ => true

namespace Ctx
variable (C : Ctx)

def memAt (mem : Nat) : Option AddressType := C.memories[mem]?.map (·.addressType)

def tableAt (t : Nat) : Option AddressType := C.tables[t]?.map (·.limits.addressType)

def structFields? (x : Nat) : Option (Array BFieldType) :=
  match C.types[x]? with
  | some { typ := .struct fs, .. } => some (fs.map (·.2))
  | _ => none

def arrayField? (x : Nat) : Option BFieldType :=
  match C.types[x]? with
  | some { typ := .array f, .. } => some f
  | _ => none

/-- A struct type without a descriptor (plain allocation is allowed). -/
def plainStruct? (x : Nat) : Option (Array BFieldType) :=
  match C.types[x]? with
  | some { typ := .struct fs, descriptor := none, .. } => some (fs.map (·.2))
  | _ => none

def funcSig? (f : Nat) : Option Sig := C.funcs[f]? >>= C.funcType?

def heapOk : HeapType Nat → Bool
  | .type x | .exact x => decide (x < C.types.size)
  | _ => true

def refAlloc (x : Nat) : BValType := .ref ⟨false, C.allocHeap x⟩

/-- Storage-type matching: packed types match only themselves. -/
def storageSub : BStorageType → BStorageType → Bool
  | .packed p, .packed q => p == q
  | .value t, .value u => C.sub t u
  | _, _ => false

/-- The heap types a cast may target: in a non-continuation hierarchy. -/
def castTop? (r : RefType Nat) : Option (HeapType Nat) :=
  if C.heapOk r.typ then
    match C.env.topOf r.typ with
    | some .cont | none => none
    | some t => some t
  else none

end Ctx

/-- The instructions `plainType?` covers. -/
def plainScope : BInstr → Bool
  | .const _ | .binOp _ | .unOp _ | .i32WrapI64 | .i64ExtendI32 _ | .f32DemoteF64
  | .f64PromoteF32 | .globalGet _ | .globalSet _ | .load .. | .loadS .. | .store ..
  | .storeS .. | .memorySize _ | .memoryGrow _ | .memoryFill _ | .memoryCopy .. | .memoryInit ..
  | .dataDrop _ | .tableGet _ | .tableSet _ | .tableSize _ | .tableGrow _ | .tableFill _
  | .tableCopy .. | .tableInit .. | .elemDrop _ | .call _ | .callRef _ | .callIndirect ..
  | .refNull _ | .refFunc _ | .refEq | .refTest _ | .refCast _ | .structNew _
  | .structNewDefault _ | .structNewDesc _ | .structNewDefaultDesc _ | .structGet .. | .structSet ..
  | .arrayNew _ | .arrayNewDefault _ | .arrayNewFixed .. | .arrayNewData .. | .arrayNewElem ..
  | .arrayGet .. | .arraySet _ | .arrayLen | .arrayFill _ | .arrayCopy .. | .arrayInitData ..
  | .arrayInitElem .. | .refI31 | .i31Get _ | .vecConst _ | .vecLoad .. | .vecStore ..
  | .vecLoadLane .. | .vecStoreLane .. | .vecLoadSplat .. | .vecExtract .. | .vecReplace ..
  | .vecSplat _ | .vecShuffle _ | .vecUnOp _ | .vecBinOp _ | .vecTest _ | .vecBitmask _ | .vecShift _ | .vecTernOp _
  | .vecBitselect => true
  | _ => false

/-- The type of a covered ordinary instruction, `none` if it is invalid (or not covered). -/
def plainType? (C : Ctx) : BInstr → Option Sig
  | .const c => some ([], [constType c])
  | .binOp (.i32 op) => some (intBinType .i32 op)
  | .binOp (.i64 op) => some (intBinType .i64 op)
  | .binOp (.f32 op) => some (floatBinType .f32 op)
  | .binOp (.f64 op) => some (floatBinType .f64 op)
  | .unOp (.i32 op) => intUnType .i32 op
  | .unOp (.i64 op) => intUnType .i64 op
  | .unOp (.f32 op) => some (floatUnType .f32 op)
  | .unOp (.f64 op) => some (floatUnType .f64 op)
  | .i32WrapI64 => some ([.i64], [.i32])
  | .i64ExtendI32 _ => some ([.i32], [.i64])
  | .f32DemoteF64 => some ([.f64], [.f32])
  | .f64PromoteF32 => some ([.f32], [.f64])
  | .globalGet x => C.globals[x]?.map fun g => ([], [g.typ])
  | .globalSet x => match C.globals[x]? with
    | some g => if g.mutable then some ([g.typ], []) else none
    | none => none
  | .load mem m t => C.memAt mem >>= fun a =>
      if memArgOk a (numBytes t) m then some ([addrVal a], [numVal t]) else none
  | .loadS mem m t w _ => C.memAt mem >>= fun a =>
      if narrowBytes w < intBytes t && memArgOk a (narrowBytes w) m then
        some ([addrVal a], [intVal t]) else none
  | .store mem m t => C.memAt mem >>= fun a =>
      if memArgOk a (numBytes t) m then some ([addrVal a, numVal t], []) else none
  | .storeS mem m t w => C.memAt mem >>= fun a =>
      if narrowBytes w < intBytes t && memArgOk a (narrowBytes w) m then
        some ([addrVal a, intVal t], []) else none
  | .memorySize mem => C.memAt mem |>.map fun a => ([], [addrVal a])
  | .memoryGrow mem => C.memAt mem |>.map fun a => ([addrVal a], [addrVal a])
  | .memoryFill mem => C.memAt mem |>.map fun a => ([addrVal a, .i32, addrVal a], [])
  | .memoryCopy d s => do
      let a ← C.memAt d; let b ← C.memAt s
      some ([addrVal a, addrVal b, addrVal (minAddr a b)], [])
  | .memoryInit mem d => C.memAt mem >>= fun a =>
      if d < C.datas then some ([addrVal a, .i32, .i32], []) else none
  | .dataDrop d => if d < C.datas then some ([], []) else none
  | .tableGet t => C.tables[t]?.map fun tt => ([addrVal tt.limits.addressType], [.ref tt.reftype])
  | .tableSet t => C.tables[t]?.map fun tt => ([addrVal tt.limits.addressType, .ref tt.reftype], [])
  | .tableSize t => C.tableAt t |>.map fun a => ([], [addrVal a])
  | .tableGrow t => C.tables[t]?.map fun tt =>
      ([.ref tt.reftype, addrVal tt.limits.addressType], [addrVal tt.limits.addressType])
  | .tableFill t => C.tables[t]?.map fun tt =>
      let a := addrVal tt.limits.addressType
      ([a, .ref tt.reftype, a], [])
  | .tableCopy d s => do
      let td ← C.tables[d]?; let ts ← C.tables[s]?
      if C.sub (.ref ts.reftype) (.ref td.reftype) then
        let a := td.limits.addressType; let b := ts.limits.addressType
        some ([addrVal a, addrVal b, addrVal (minAddr a b)], [])
      else none
  | .tableInit t e => do
      let tt ← C.tables[t]?; let et ← C.elems[e]?
      if C.sub (.ref et) (.ref tt.reftype) then
        some ([addrVal tt.limits.addressType, .i32, .i32], []) else none
  | .elemDrop e => if e < C.elems.size then some ([], []) else none
  | .call f => C.funcSig? f
  | .callRef t => C.funcType? t |>.map fun s => (s.1 ++ [refNullTo t], s.2)
  | .callIndirect tb tu => do
      let tt ← C.tables[tb]?; let s ← C.funcType? tu
      if C.sub (.ref tt.reftype) (.ref ⟨true, .func⟩) then
        some (s.1 ++ [addrVal tt.limits.addressType], s.2) else none
  | .refNull h => if C.heapOk h then some ([], [.ref ⟨true, h⟩]) else none
  | .refFunc f => match C.funcs[f]? with
    | some x => if C.refs.contains f then
        some ([], [.ref ⟨false, if C.funcExact[f]?.getD false then .exact x else .type x⟩])
      else none
    | none => none
  | .refEq => some ([.ref ⟨true, .eq⟩, .ref ⟨true, .eq⟩], [.i32])
  | .refTest r => C.castTop? r |>.map fun t => ([.ref ⟨true, t⟩], [.i32])
  | .refCast r => C.castTop? r |>.map fun t => ([.ref ⟨true, t⟩], [.ref r])
  | .structNew x => C.plainStruct? x |>.map fun fs =>
      (fs.toList.map (unpack ·.typ), [C.refAlloc x])
  | .structNewDefault x => C.plainStruct? x >>= fun fs =>
      if fs.all (defaultable <| unpack ·.typ) then some ([], [C.refAlloc x]) else none
  | .structNewDesc x => match C.types[x]?, C.structFields? x with
    | some { descriptor := some d, .. }, some fs =>
      some (fs.toList.map (unpack ·.typ) ++ [.ref ⟨true, .exact d⟩], [.ref ⟨false, .exact x⟩])
    | _, _ => none
  | .structNewDefaultDesc x => match C.types[x]?, C.structFields? x with
    | some { descriptor := some d, .. }, some fs =>
      if fs.all (defaultable <| unpack ·.typ) then
        some ([.ref ⟨true, .exact d⟩], [.ref ⟨false, .exact x⟩]) else none
    | _, _ => none
  | .structGet s x f => C.structFields? x >>= fun fs => fs[f]? >>= fun ft =>
      if isPacked ft.typ == s.isSome then some ([refNullTo x], [unpack ft.typ]) else none
  | .structSet x f => C.structFields? x >>= fun fs => fs[f]? >>= fun ft =>
      if ft.mutable then some ([refNullTo x, unpack ft.typ], []) else none
  | .arrayNew x => C.arrayField? x |>.map fun ft => ([unpack ft.typ, .i32], [C.refAlloc x])
  | .arrayNewDefault x => C.arrayField? x >>= fun ft =>
      if defaultable (unpack ft.typ) then some ([.i32], [C.refAlloc x]) else none
  | .arrayNewFixed x n => C.arrayField? x |>.map fun ft =>
      (List.replicate n (unpack ft.typ), [C.refAlloc x])
  | .arrayNewData x d => C.arrayField? x >>= fun ft =>
      if isNumVec (unpack ft.typ) && d < C.datas then some ([.i32, .i32], [C.refAlloc x])
      else none
  | .arrayNewElem x e => do
      let ft ← C.arrayField? x; let et ← C.elems[e]?
      if !isPacked ft.typ && C.sub (.ref et) (unpack ft.typ) then
        some ([.i32, .i32], [C.refAlloc x]) else none
  | .arrayGet s x => C.arrayField? x >>= fun ft =>
      if isPacked ft.typ == s.isSome then some ([refNullTo x, .i32], [unpack ft.typ]) else none
  | .arraySet x => C.arrayField? x >>= fun ft =>
      if ft.mutable then some ([refNullTo x, .i32, unpack ft.typ], []) else none
  | .arrayLen => some ([.ref ⟨true, .array⟩], [.i32])
  | .arrayFill x => C.arrayField? x >>= fun ft =>
      if ft.mutable then some ([refNullTo x, .i32, unpack ft.typ, .i32], []) else none
  | .arrayCopy d s => do
      let fd ← C.arrayField? d; let fs ← C.arrayField? s
      if fd.mutable && C.storageSub fs.typ fd.typ then
        some ([refNullTo d, .i32, refNullTo s, .i32, .i32], []) else none
  | .arrayInitData x d => C.arrayField? x >>= fun ft =>
      if ft.mutable && isNumVec (unpack ft.typ) && d < C.datas then
        some ([refNullTo x, .i32, .i32, .i32], []) else none
  | .arrayInitElem x e => do
      let ft ← C.arrayField? x; let et ← C.elems[e]?
      if ft.mutable && !isPacked ft.typ && C.sub (.ref et) (unpack ft.typ) then
        some ([refNullTo x, .i32, .i32, .i32], []) else none
  | .refI31 => some ([.i32], [.ref ⟨false, .i31⟩])
  | .i31Get _ => some ([.ref ⟨true, .i31⟩], [.i32])
  | .vecConst v => if v.size = 16 then some ([], [.v128]) else none
  | .vecLoad mem op m => C.memAt mem >>= fun a =>
      if memArgOk a (vecLoadBytes op) m then some ([addrVal a], [.v128]) else none
  | .vecStore mem m => C.memAt mem >>= fun a =>
      if memArgOk a 16 m then some ([addrVal a, .v128], []) else none
  | .vecLoadLane mem w m lane => C.memAt mem >>= fun a =>
      if memArgOk a (laneWidthBytes w) m && lane < 16 / laneWidthBytes w then
        some ([addrVal a, .v128], [.v128]) else none
  | .vecStoreLane mem w m lane => C.memAt mem >>= fun a =>
      if memArgOk a (laneWidthBytes w) m && lane < 16 / laneWidthBytes w then
        some ([addrVal a, .v128], []) else none
  | .vecLoadSplat mem w m => C.memAt mem >>= fun a =>
      if memArgOk a (laneWidthBytes w) m then some ([addrVal a], [.v128]) else none
  | .vecExtract s sg lane =>
      let narrow := match s with | .i8x16 | .i16x8 => true | _ => false
      if lane < laneCount s && narrow == sg.isSome then some ([.v128], [laneVal s]) else none
  | .vecReplace s lane => if lane < laneCount s then some ([.v128, laneVal s], [.v128]) else none
  | .vecSplat s => some ([laneVal s], [.v128])
  | .vecUnOp op => if vecUnExists op then some ([.v128], [.v128]) else none
  | .vecBinOp op => if vecBinExists op then some ([.v128, .v128], [.v128]) else none
  | .vecShuffle ls => if ls.size = 16 && ls.data.all (· < 32) then
      some ([.v128, .v128], [.v128]) else none
  | .vecTest .anyTrue => some ([.v128], [.i32])
  | .vecTest (.allTrue s) => if isIntShape s then some ([.v128], [.i32]) else none
  | .vecBitmask s => if isIntShape s then some ([.v128], [.i32]) else none
  | .vecShift (.shl s) | .vecShift (.shr _ s) =>
      if isIntShape s then some ([.v128, .i32], [.v128]) else none
  | .vecTernOp (.relaxedLaneSelect s) =>
      if isIntShape s then some ([.v128, .v128, .v128], [.v128]) else none
  | .vecTernOp _ | .vecBitselect => some ([.v128, .v128, .v128], [.v128])
  | _ => none

end Silmaril.Wasm.Wax.Full.Validate
