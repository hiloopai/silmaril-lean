module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs

@[expose] public section

/-! # Wax full lowering, T7: the representable domain, stated independently

`inCore t` says that the target construct `t` lies in the shared Core domain. It is
stated without the projection `toCore…`. Its conditions are:

* **no proposal feature**: no stack switching, wide arithmetic, threads, custom descriptors,
  custom page sizes or legacy exceptions;
* **no hint**: no `hinted` node;
* **an opcode**: opcode-only instructions are read off the *Wax encoder's* opcode tables
  (`Full.Binary.unOpCode`, `vecBinOpCode`, `loadSCode`, …). This is a different module from
  the bridge;
* **ranges**: indices below `2^32`, offsets and limits below `2^64`, lanes below `256`,
  16-byte `v128` immediates, and alignments `2^a` with `a < 64` (by enumeration, not by
  `Nat.log2`);
* **no annotation** in the type syntax, and no declarative data segment. The function and
  code sections must have the same length.

`Domain.Thms` proves `inCoreModule t = true ↔ ∃ m l, toCoreModule t = .ok (m, l)`, and the
same for instructions and types. On this domain, the projection and the embedding are
exact inverses (`Bridge.Module.Thms`). Outside it, the projection names the obstacle.

What this predicate does *not* constrain: the table initializer form (`Layout`), and
everything outside the payload, `Target.Metadata` (names, `target_features`, hints,
priorities) and `Target.Encoding` (compact-import grouping). These never cross the
bridge. `Bridge.Codec.Thms` separates them at the byte level: custom sections and
framing.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

/-- An index the Core syntax can hold. -/
def idxOk (n : Nat) : Bool := decide (n < 2 ^ 32)

def heapOk : Target.HeapType Nat → Bool
  | .cont | .noCont | .exact _ => false
  | .type i => idxOk i
  | _ => true

def refOk (r : Target.RefType Nat) : Bool := heapOk r.typ

def valOk : Target.BValType → Bool
  | .ref r => refOk r
  | .alias a => nomatch a
  | _ => true

def storageOk : Target.BStorageType → Bool
  | .value v => valOk v
  | .packed _ => true

def fieldOk (f : Target.BFieldType) : Bool := storageOk f.typ

def compOk : Target.BCompType → Bool
  | .func f => f.params.toList.all (fun p => p.1.isNone && valOk p.2) && f.results.toList.all valOk
  | .struct fs => fs.toList.all fun p => p.1.isNone && fieldOk p.2
  | .array f => fieldOk f
  | .cont _ => false

def subOk (s : Target.BSubType) : Bool :=
  s.descriptor.isNone && s.describes.isNone && s.supertype.all idxOk && compOk s.typ

def recOk (r : Target.BRecType) : Bool := r.toList.all fun p => p.1.isNone && subOk p.2

def limitsOk (l : Target.Limits) : Bool :=
  !l.shared && l.pageSizeLog2.isNone && decide (l.min < 2 ^ 64) && l.max.all (· < 2 ^ 64)

def tableTypeOk (t : Target.TableType Nat) : Bool := limitsOk t.limits && refOk t.reftype

def globalTypeOk (g : Target.BGlobalType) : Bool := valOk g.typ

def blockTypeOk : Option (Target.BlockType Target.Spelling.binary) → Bool
  | none => true
  | some (.valType v) => valOk v
  | some (.typeUse i) => idxOk i

def catchOk : Target.Catch Target.Spelling.binary → Bool
  | .catch t l | .catchRef t l => idxOk t && idxOk l
  | .catchAll l | .catchAllRef l => idxOk l

/-- An alignment in bytes `2^a` with `a < 64`, by enumeration of the 64 candidates. -/
def alignOk (n : Nat) : Bool := (List.range 64).any (2 ^ · == n)

def memArgOk (m : Target.MemArg) : Bool := alignOk m.align && decide (m.offset < 2 ^ 64)

/-- A memory access: memory index and `memarg`. -/
def memOk (x : Nat) (m : Target.MemArg) : Bool := idxOk x && memArgOk m

def laneOk (l : Nat) : Bool := decide (l < 256)

mutual

/-- A target instruction in the shared Core domain. -/
def inCore : Target.BInstr → Bool
  | .block () bt b | .loop () bt b => blockTypeOk bt && inCoreList b
  | .if () bt t e => blockTypeOk bt && inCoreList t && inCoreList e
  | .tryTable () bt cs b => blockTypeOk bt && cs.all catchOk && inCoreList b
  -- proposal features
  | .try .. | .contNew _ | .contBind .. | .suspend _ | .resume .. | .resumeThrow ..
  | .resumeThrowRef .. | .switch .. | .brOnCastDescEq .. | .brOnCastDescEqFail ..
  | .refCastDescEq _ | .refGetDesc _ | .structNewDesc _ | .structNewDefaultDesc _
  | .atomic .. | .atomicFence | .add128 | .sub128 | .mulWide _ => false
  -- hints
  | .hinted .. => false
  -- no immediates
  | .unreachable | .nop | .throwRef | .return | .drop | .refIsNull | .refAsNonNull | .refEq
  | .arrayLen | .refI31 | .i31Get _ | .i32WrapI64 | .i64ExtendI32 _ | .f32DemoteF64
  | .f64PromoteF32 | .externConvertAny | .anyConvertExtern | .vecBitselect | .vecSplat _
  | .binOp _ | .const _ => true
  -- opcode tables of the Wax encoder
  | .unOp op => (Full.Binary.unOpCode op).isSome
  | .vecUnOp op => (Full.Binary.vecUnOpCode op).isSome
  | .vecBinOp op => (Full.Binary.vecBinOpCode op).isSome
  | .vecTernOp op => (Full.Binary.vecTernOpCode op).isSome
  | .vecTest op => (Full.Binary.vecTestCode op).isSome
  | .vecShift op => (Full.Binary.vecShiftCode op).isSome
  | .vecBitmask s => (Full.Binary.vecBitmaskCode s).isSome
  -- indices
  | .throw x | .br x | .brIf x | .brOnNull x | .brOnNonNull x | .call x | .callRef x
  | .returnCall x | .returnCallRef x | .localGet x | .localSet x | .localTee x
  | .globalGet x | .globalSet x | .memorySize x | .memoryGrow x | .memoryFill x
  | .dataDrop x | .tableGet x | .tableSet x | .tableSize x | .tableGrow x | .tableFill x
  | .elemDrop x | .refFunc x | .structNew x | .structNewDefault x | .arrayNew x
  | .arrayNewDefault x | .arraySet x | .arrayFill x | .arrayGet _ x => idxOk x
  | .callIndirect x y | .returnCallIndirect x y | .memoryCopy x y | .memoryInit x y
  | .tableCopy x y | .tableInit x y | .structGet _ x y | .structSet x y | .arrayNewData x y
  | .arrayNewElem x y | .arrayCopy x y | .arrayInitData x y | .arrayInitElem x y =>
    idxOk x && idxOk y
  | .arrayNewFixed x n => idxOk x && idxOk n
  | .brTable ls d => ls.all idxOk && idxOk d
  | .brOnCast l a b | .brOnCastFail l a b => idxOk l && refOk a && refOk b
  | .select ts => ts.all (·.all valOk)
  | .refNull h => heapOk h
  | .refTest r | .refCast r => refOk r
  -- memory
  | .load x m _ | .store x m _ | .vecStore x m | .vecLoad x _ m | .vecLoadSplat x _ m =>
    memOk x m
  | .loadS x m t w s => memOk x m && (Full.Binary.loadSCode t w s).isSome
  | .storeS x m t w => memOk x m && (Full.Binary.storeSCode t w).isSome
  | .vecLoadLane x _ m l | .vecStoreLane x _ m l => memOk x m && laneOk l
  -- vector immediates
  | .vecConst v => decide (v.size = 16)
  | .vecShuffle _ => true
  | .vecExtract s g l => (Full.Binary.vecExtractCode s g).isSome && laneOk l
  | .vecReplace _ l => laneOk l

/-- A target instruction sequence in the shared Core domain. -/
def inCoreList : List Target.BInstr → Bool
  | [] => true
  | i :: is => inCore i && inCoreList is

end

/-! ## Modules -/

def externOk : Target.ImportDesc → Bool
  | .func exact t => !exact && idxOk t
  | .table t => tableTypeOk t
  | .memory l => limitsOk l
  | .global g => globalTypeOk g
  | .tag t => idxOk t

def exprsOk (es : List (List Target.BInstr)) : Bool := es.all inCoreList

def tableOk (t : Target.Table) : Bool := tableTypeOk t.type && t.init.all inCoreList

def globalOk (g : Target.Global) : Bool := globalTypeOk g.type && inCoreList g.init

def elemOk (e : Target.Elem) : Bool :=
  refOk e.type && exprsOk e.init &&
    match e.mode with
    | .active x off => idxOk x && inCoreList off
    | _ => true

def dataOk (d : Target.Data) : Bool :=
  match d.mode with
  | .active x off => idxOk x && inCoreList off
  | .passive => true
  | .declare => false

def codeOk (c : Target.Code) : Bool := c.locals.all valOk && inCoreList c.body

/-- A target payload in the shared Core domain. The table initializer form is
unconstrained. -/
def inCoreModule (t : Target.Module) : Bool :=
  t.types.all recOk && t.imports.all (externOk ·.desc) &&
  decide (t.functions.length = t.code.length) && t.functions.all idxOk && t.code.all codeOk &&
  t.tables.all tableOk && t.memories.all limitsOk && t.tags.all idxOk &&
  t.globals.all globalOk && t.exports.all (idxOk ·.index) && t.start.all idxOk &&
  t.elem.all elemOk && t.data.all dataOk

end Silmaril.Wasm.Wax.Full.Bridge
