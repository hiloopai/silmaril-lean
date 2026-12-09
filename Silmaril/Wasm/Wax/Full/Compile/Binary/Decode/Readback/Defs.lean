module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Module.Defs

@[expose] public section

/-! # Readback judgements between the Wax target writer and decoder

Two judgements connect the writer's encoders (`Binary.Enc`) and the decoder's readers
(`Decode.Dec`) through a byte list:

* `Emits e bs`: from any writer state, `e` succeeds and appends exactly `bs`. Its hints
  are left unchanged.
* `Reads d bs a`: from any cursor (within its input) whose remaining input starts with `bs`, `d` returns
  `a` and moves the cursor exactly past `bs`. The rest of the cursor (the bytes, hints,
  origin and matched offsets) is unchanged. What follows `bs` is not read.

A readback law for an encoder `w` and a reader `r` says that the bytes `w x` emits
are read back by `r` as `norm x`, where `norm` erases what the binary format does not
carry. The laws are stated in `Readback.Thms`.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

/-- The bytes of the input from the cursor on. -/
def Cursor.rest (c : Cursor) : List UInt8 := c.bytes.data.toList.drop c.pos

/-- `d` reads exactly `bs` and returns `a`. -/
def Reads {α : Type} (d : Dec α) (bs : List UInt8) (a : α) : Prop :=
  ∀ (c : Cursor) (rest : List UInt8), c.pos ≤ c.bytes.size → c.rest = bs ++ rest →
    d.run c = .ok (a, { c with pos := c.pos + bs.length })

/-- `Reads`, from the cursors that carry no hints to attach (instruction sequences
decoded without a hint table). -/
def ReadsN {α : Type} (d : Dec α) (bs : List UInt8) (a : α) : Prop :=
  ∀ (c : Cursor) (rest : List UInt8), c.hints = #[] → c.pos ≤ c.bytes.size →
    c.rest = bs ++ rest → d.run c = .ok (a, { c with pos := c.pos + bs.length })

/-- `e` appends exactly `bs` and leaves the hints alone. -/
def Emits (e : Enc Unit) (bs : List UInt8) : Prop :=
  ∀ s : Out, e.run s = .ok ((), { s with bytes := s.bytes ++ bs.toArray })

/-! ## Bounds and normal forms

`Fits.*` are the bounds under which the writer succeeds and the reader takes its bytes
back: every index fits a `u32`, every limit a `u64`, every vector length a `u32`, a page
size exponent is at most 64, and a table has no page size. The reader enforces the last
two as malformedness (as upstream does), while the writer would write them.

`Norm.*` erase what the binary format does not carry: the names of function parameters
and struct fields. -/

open Target

/-- Index bounds of a heap type: its type index fits a `u32`. -/
def Fits.heapType : Target.HeapType Nat → Prop
  | .type i | .exact i => i < 2 ^ 32
  | _ => True

/-- Index bounds of a reference type. -/
def Fits.refType (r : Target.RefType Nat) : Prop := Fits.heapType r.typ

/-- Index bounds of a value type. -/
def Fits.valType : BValType → Prop
  | .ref r => Fits.refType r
  | _ => True

def Fits.storageType : BStorageType → Prop
  | .value v => Fits.valType v
  | .packed _ => True

def Fits.fieldType (f : BFieldType) : Prop := Fits.storageType f.typ

def Fits.globalType (g : BGlobalType) : Prop := Fits.valType g.typ

/-- Bounds of limits that the writer emits and the reader takes back: `u64` bounds, a page
size exponent of at most 64, and, for a table (`memory = false`), no page size. -/
def Fits.limits (memory : Bool) (l : Target.Limits) : Prop :=
  l.min < 2 ^ 64 ∧ (∀ m, l.max = some m → m < 2 ^ 64) ∧
  (∀ p, l.pageSizeLog2 = some p → memory = true ∧ p ≤ 64)

def Fits.tableType (t : Target.TableType Nat) : Prop := Fits.refType t.reftype ∧ Fits.limits false t.limits

/-- A function type without its parameter names (the binary format has none). -/
def Norm.funcType (f : BFuncType) : BFuncType :=
  ⟨f.params.map fun p => (none, p.2), f.results⟩

def Norm.compType : BCompType → BCompType
  | .func f => .func (Norm.funcType f)
  | .struct fs => .struct (fs.map fun p => (none, p.2))
  | c => c

def Norm.subType (s : BSubType) : BSubType := { s with typ := Norm.compType s.typ }

def Fits.funcType (f : BFuncType) : Prop :=
  f.params.size < 2 ^ 32 ∧ f.results.size < 2 ^ 32 ∧
  (∀ p ∈ f.params.toList, Fits.valType p.2) ∧ ∀ v ∈ f.results.toList, Fits.valType v

def Fits.compType : BCompType → Prop
  | .func f => Fits.funcType f
  | .struct fs => fs.size < 2 ^ 32 ∧ ∀ p ∈ fs.toList, Fits.fieldType p.2
  | .array f => Fits.fieldType f
  | .cont i => i < 2 ^ 32

def Fits.subType (s : BSubType) : Prop :=
  Fits.compType s.typ ∧ (∀ x, s.supertype = some x → x < 2 ^ 32) ∧
  (∀ x, s.describes = some x → x < 2 ^ 32) ∧ (∀ x, s.descriptor = some x → x < 2 ^ 32)

def Fits.recType (t : BRecType) : Prop := t.size < 2 ^ 32 ∧ ∀ p ∈ t.toList, Fits.subType p.2

/-- A recursion group without its type names. -/
def Norm.recType (t : BRecType) : BRecType := t.map fun p => (none, Norm.subType p.2)

def Fits.importDesc : Target.ImportDesc → Prop
  | .func _ t | .tag t => t < 2 ^ 32
  | .table t => Fits.tableType t
  | .memory l => Fits.limits true l
  | .global g => Fits.globalType g

/-- The bounds of a written import entry. A group is nonempty and (as the writer's
`importEntries` guarantees) a `0x7F` group of two or more does not share one
description. -/
def Fits.importEntry : Binary.ImportEntry → Prop
  | .single i => i.module.utf8ByteSize < 2 ^ 32 ∧ i.name.utf8ByteSize < 2 ^ 32 ∧
      Fits.importDesc i.desc
  | .byModule m items => m.utf8ByteSize < 2 ^ 32 ∧ items ≠ [] ∧ items.length < 2 ^ 32 ∧
      (∀ p ∈ items, p.1.utf8ByteSize < 2 ^ 32 ∧ Fits.importDesc p.2) ∧
      (items.length ≥ 2 → ¬ items.all (·.2 == (items.head?.map (·.2)).getD default))
  | .byModuleAndDesc m d names => m.utf8ByteSize < 2 ^ 32 ∧ names ≠ [] ∧
      names.length < 2 ^ 32 ∧ Fits.importDesc d ∧ ∀ n ∈ names, n.utf8ByteSize < 2 ^ 32

/-- The imports of a written entry. -/
def entryImports : Binary.ImportEntry → List Target.Import
  | .single i => [i]
  | .byModule m items => items.map fun (n, d) => ⟨m, n, d⟩
  | .byModuleAndDesc m d names => names.map fun n => ⟨m, n, d⟩

/-- The grouping the decoder reports for a written entry: a `0x7E` group of two or more
reads as `byModule`, since the writer writes `byModule` groups with a shared
description that way. -/
def Norm.importGroup : Binary.ImportEntry → Target.ImportGroup
  | .single _ => .single
  | .byModule _ items => .byModule items.length
  | .byModuleAndDesc _ _ names => if names.length = 1 then .byModuleAndDesc 1 else .byModule names.length

mutual
/-- Whether an instruction has no `hinted` node (the payload's bodies are hint-free). -/
def HintFree.instr : Target.BInstr → Bool
  | .block _ _ b => HintFree.list b
  | .loop _ _ b => HintFree.list b
  | .if _ _ a e => HintFree.list a && HintFree.list e
  | .tryTable _ _ _ b => HintFree.list b
  | .try _ _ b cs ca => HintFree.list b && HintFree.catches cs && HintFree.opt ca
  | .hinted _ _ => false
  | _ => true
def HintFree.list : List Target.BInstr → Bool
  | [] => true
  | i :: is => HintFree.instr i && HintFree.list is
def HintFree.catches : List (Nat × List Target.BInstr) → Bool
  | [] => true
  | (_, b) :: cs => HintFree.list b && HintFree.catches cs
def HintFree.opt : Option (List Target.BInstr) → Bool
  | none => true
  | some b => HintFree.list b
end

/-- Hints sorted by strictly increasing ordinal (the order `Target.detachHints` produces). -/
def HintsSorted (hs : List (Nat × Target.Hints Nat)) : Prop := hs.Pairwise fun a b => a.1 < b.1

/-- The hints a table holds at body offset `off`, in table order: what the decoder's
`takeHints off` collects. Two tables with the same `hintsAt` at every offset are
indistinguishable to the decoder. -/
def hintsAt (off : Nat) (H : List (Nat × Target.Hints Nat)) : List (Target.Hints Nat) :=
  H.filterMap fun (o, h) => if o = off then some h else none

/-! ## Instructions: the writer's acceptance conditions -/

def Fits.blockType : Option (Target.BlockType Target.Spelling.binary) → Prop
  | none => True
  | some (.valType v) => Fits.valType v
  | some (.typeUse t) => t < 2 ^ 32

/-- The writer's bounds on a memory argument: `align` a power of two whose exponent fits
the six-bit field the reader takes (bit 6 announces a memory index), a `u64` offset and a
`u32` memory index. -/
def Fits.memArg (m : Target.MemArg) (mem : Nat) : Prop :=
  m.align ≠ 0 ∧ 2 ^ Nat.log2 m.align = m.align ∧ Nat.log2 m.align < 64 ∧
    m.offset < 2 ^ 64 ∧ mem < 2 ^ 32

def Fits.onClause : Target.OnClause Target.Spelling.binary → Prop
  | .onLabel t l => t < 2 ^ 32 ∧ l < 2 ^ 32
  | .onSwitch t => t < 2 ^ 32

def Fits.catchClause : Target.Catch Target.Spelling.binary → Prop
  | .catch t l | .catchRef t l => t < 2 ^ 32 ∧ l < 2 ^ 32
  | .catchAll l | .catchAllRef l => l < 2 ^ 32

mutual
/-- The writer's acceptance conditions on an instruction, together with the reader's own
bounds: the instructions whose readback is proved (`Readback.Thms`). Every index fits a
`u32` and every vector length a `u32`; opcode tables have an entry (`unOpCode`,
`loadSCode`, `storeSCode`, the atomics and SIMD tables); memory arguments satisfy
`Fits.memArg`; lanes are below their lane count; `v128` immediates have 16 bytes and
shuffle lanes are below 32. `hinted` nodes are excluded (`False`): bodies of the payload are
hint-free, and hints are read through the hint table. -/
def Fits.instr : Target.BInstr → Prop
  | .block _ ty b | .loop _ ty b => Fits.blockType ty ∧ Fits.instrs b
  | .if _ ty t e => Fits.blockType ty ∧ Fits.instrs t ∧ Fits.instrs e
  | .tryTable _ ty cs b => Fits.blockType ty ∧ cs.length < 2 ^ 32 ∧
      (∀ c ∈ cs, Fits.catchClause c) ∧ Fits.instrs b
  | .try _ ty b cs ca => Fits.blockType ty ∧ Fits.instrs b ∧ Fits.handlers cs ∧ Fits.catchAll ca
  | .unreachable | .nop | .return | .drop | .throwRef | .refIsNull | .refAsNonNull | .refEq
  | .arrayLen | .refI31 | .add128 | .sub128 | .i32WrapI64 | .f32DemoteF64 | .f64PromoteF32
  | .externConvertAny | .anyConvertExtern | .select none | .mulWide _ | .i64ExtendI32 _
  | .i31Get _ | .const _ | .binOp _ | .atomicFence => True
  | .unOp op => Binary.unOpCode op ≠ none
  | .throw x | .br x | .brIf x | .brOnNull x | .brOnNonNull x | .call x | .callRef x
  | .returnCall x | .returnCallRef x | .localGet x | .localSet x | .localTee x | .globalGet x
  | .globalSet x | .tableGet x | .tableSet x | .memorySize x | .memoryGrow x | .refFunc x
  | .contNew x | .suspend x | .structNew x | .structNewDefault x | .arrayNew x
  | .arrayNewDefault x | .arraySet x | .arrayFill x | .refGetDesc x | .structNewDesc x
  | .structNewDefaultDesc x | .dataDrop x | .elemDrop x | .tableSize x | .tableGrow x
  | .tableFill x | .memoryFill x | .arrayGet _ x => x < 2 ^ 32
  | .callIndirect x y | .returnCallIndirect x y | .contBind x y | .switch x y | .tableCopy x y
  | .tableInit x y | .memoryCopy x y | .memoryInit x y | .structGet _ x y | .structSet x y
  | .arrayNewFixed x y | .arrayNewData x y | .arrayNewElem x y | .arrayCopy x y
  | .arrayInitData x y | .arrayInitElem x y => x < 2 ^ 32 ∧ y < 2 ^ 32
  | .brTable ls d => ls.length < 2 ^ 32 ∧ (∀ l ∈ ls, l < 2 ^ 32) ∧ d < 2 ^ 32
  | .refNull h => Fits.heapType h
  | .refTest r | .refCast r | .refCastDescEq r => Fits.refType r
  | .brOnCast l r₁ r₂ | .brOnCastFail l r₁ r₂ | .brOnCastDescEq l r₁ r₂
  | .brOnCastDescEqFail l r₁ r₂ => l < 2 ^ 32 ∧ Fits.refType r₁ ∧ Fits.refType r₂
  | .select (some ts) => ts.length < 2 ^ 32 ∧ ∀ t ∈ ts, Fits.valType t
  | .resume t cs | .resumeThrowRef t cs =>
      t < 2 ^ 32 ∧ cs.length < 2 ^ 32 ∧ ∀ c ∈ cs, Fits.onClause c
  | .resumeThrow t tag cs =>
      t < 2 ^ 32 ∧ tag < 2 ^ 32 ∧ cs.length < 2 ^ 32 ∧ ∀ c ∈ cs, Fits.onClause c
  | .load mem m _ | .store mem m _ => Fits.memArg m mem
  | .loadS mem m t w s => Fits.memArg m mem ∧ Binary.loadSCode t w s ≠ none
  | .storeS mem m t w => Fits.memArg m mem ∧ Binary.storeSCode t w ≠ none
  | .atomic mem op m => Fits.memArg m mem ∧ Target.Atomics.opcode? op ≠ none
  | .vecConst v => v.size = 16
  | .vecShuffle v => v.size = 16 ∧ ∀ b ∈ v.toList, b.toNat < 32
  | .vecUnOp op => Binary.vecUnOpCode op ≠ none
  | .vecBinOp op => Binary.vecBinOpCode op ≠ none
  | .vecTernOp op => Binary.vecTernOpCode op ≠ none
  | .vecTest op => Binary.vecTestCode op ≠ none
  | .vecShift op => Binary.vecShiftCode op ≠ none
  | .vecBitmask s => Binary.vecBitmaskCode s ≠ none
  | .vecSplat _ | .vecBitselect => True
  | .vecExtract s sg lane => Binary.vecExtractCode s sg ≠ none ∧ lane < Binary.laneCount s
  | .vecReplace s lane => lane < Binary.laneCount s
  | .vecLoad mem _ m | .vecStore mem m | .vecLoadSplat mem _ m => Fits.memArg m mem
  | .vecLoadLane mem w m lane | .vecStoreLane mem w m lane =>
      Fits.memArg m mem ∧ lane < Binary.laneWidthCount w
  | .hinted _ _ => False
/-- Every instruction of a sequence fits. -/
def Fits.instrs : List Target.BInstr → Prop
  | [] => True
  | i :: is => Fits.instr i ∧ Fits.instrs is
/-- The `catch` clauses of a legacy `try`. -/
def Fits.handlers : List (Nat × List Target.BInstr) → Prop
  | [] => True
  | (t, b) :: cs => t < 2 ^ 32 ∧ Fits.instrs b ∧ Fits.handlers cs
/-- The optional `catch_all` of a legacy `try`. -/
def Fits.catchAll : Option (List Target.BInstr) → Prop
  | none => True
  | some b => Fits.instrs b
end

/-! ## Instructions with hints -/

/-- The instructions with nested bodies, and `hinted` wrappers: the ones `instr` does not
hand to `plainInstr`. -/
def structuredInstr : Target.BInstr → Bool
  | .block .. | .loop .. | .if .. | .tryTable .. | .try .. | .hinted .. => true
  | _ => false

mutual
/-- The hinted fragment: a `Fits.instr` skeleton in which every instruction carries at
most one `hinted` wrapper. This is the shape `Target.attachHints` gives a `Fits.instrs`
body (its hints have distinct ordinals). -/
inductive HFits.instr : Target.BInstr → Prop
  | wrap (h : Target.Hints Nat) {j : Target.BInstr} : HFits.core j → HFits.instr (.hinted h j)
  | bare {j : Target.BInstr} : HFits.core j → HFits.instr j
/-- An instruction of the hinted fragment without its wrapper. -/
inductive HFits.core : Target.BInstr → Prop
  | leaf {i : Target.BInstr} : Fits.instr i → structuredInstr i = false → HFits.core i
  | block {ty : Option (Target.BlockType Target.Spelling.binary)} {b : List Target.BInstr} :
      Fits.blockType ty → HFits.instrs b → HFits.core (.block () ty b)
  | loop {ty : Option (Target.BlockType Target.Spelling.binary)} {b : List Target.BInstr} :
      Fits.blockType ty → HFits.instrs b → HFits.core (.loop () ty b)
  | if {ty : Option (Target.BlockType Target.Spelling.binary)} {t e : List Target.BInstr} :
      Fits.blockType ty → HFits.instrs t → HFits.instrs e → HFits.core (.if () ty t e)
  | tryTable {ty : Option (Target.BlockType Target.Spelling.binary)}
      {cs : List (Target.Catch Target.Spelling.binary)} {b : List Target.BInstr} :
      Fits.blockType ty → cs.length < 2 ^ 32 → (∀ c ∈ cs, Fits.catchClause c) →
      HFits.instrs b → HFits.core (.tryTable () ty cs b)
  | try {ty : Option (Target.BlockType Target.Spelling.binary)} {b : List Target.BInstr}
      {cs : List (Nat × List Target.BInstr)} {ca : Option (List Target.BInstr)} :
      Fits.blockType ty → HFits.instrs b → HFits.handlers cs → HFits.catchAll ca →
      HFits.core (.try () ty b cs ca)
/-- Sequences of the hinted fragment. -/
inductive HFits.instrs : List Target.BInstr → Prop
  | nil : HFits.instrs []
  | cons {i : Target.BInstr} {is : List Target.BInstr} : HFits.instr i → HFits.instrs is →
      HFits.instrs (i :: is)
/-- The `catch` clauses of a legacy `try` in the hinted fragment. -/
inductive HFits.handlers : List (Nat × List Target.BInstr) → Prop
  | nil : HFits.handlers []
  | cons {t : Nat} {b : List Target.BInstr} {cs : List (Nat × List Target.BInstr)} :
      t < 2 ^ 32 → HFits.instrs b → HFits.handlers cs → HFits.handlers ((t, b) :: cs)
/-- The optional `catch_all` of a legacy `try` in the hinted fragment. -/
inductive HFits.catchAll : Option (List Target.BInstr) → Prop
  | none : HFits.catchAll none
  | some {b : List Target.BInstr} : HFits.instrs b → HFits.catchAll (some b)
end

/-! ## Expression-bearing section entries -/

/-- A table entry: its type, and its initializer expression if any. -/
def Fits.table (t : Target.Table) : Prop :=
  Fits.tableType t.type ∧ ∀ e, t.init = some e → Fits.instrs e

/-- An element segment: its type, items and active offset. -/
def Fits.elem (e : Target.Elem) : Prop :=
  Fits.refType e.type ∧ e.init.length < 2 ^ 32 ∧ (∀ x ∈ e.init, Fits.instrs x) ∧
    ∀ t off, e.mode = .active t off → t < 2 ^ 32 ∧ Fits.instrs off

/-- A data segment: a `u32` size, not declarative, and its active offset. -/
def Fits.data (d : Target.Data) : Prop :=
  d.init.size < 2 ^ 32 ∧ d.mode ≠ .declare ∧
    ∀ m off, d.mode = .active m off → m < 2 ^ 32 ∧ Fits.instrs off

/-! ## Modules -/

/-- The bounds under which the module writer's output is read back by `decodeModule`:
the per-section bounds of the readback laws (`Readback.Defs`), and the structural facts
the decoder checks. -/
structure Fits.module (m : Target.Module) : Prop where
  types_len : m.types.length < 2 ^ 32
  types : ∀ t ∈ m.types, Fits.recType t
  imports_len : m.imports.length < 2 ^ 32
  imports : ∀ i ∈ m.imports, Fits.importEntry (.single i)
  functions_len : m.functions.length < 2 ^ 32
  functions : ∀ f ∈ m.functions, f < 2 ^ 32
  tables_len : m.tables.length < 2 ^ 32
  tables : ∀ t ∈ m.tables, Fits.table t
  memories_len : m.memories.length < 2 ^ 32
  memories : ∀ l ∈ m.memories, Fits.limits true l
  tags_len : m.tags.length < 2 ^ 32
  tags : ∀ t ∈ m.tags, t < 2 ^ 32
  globals_len : m.globals.length < 2 ^ 32
  globals : ∀ g ∈ m.globals, Fits.globalType g.type ∧ Fits.instrs g.init
  exports_len : m.exports.length < 2 ^ 32
  exports : ∀ e ∈ m.exports, e.name.utf8ByteSize < 2 ^ 32 ∧ e.index < 2 ^ 32
  start : ∀ s, m.start = some s → s < 2 ^ 32
  elem_len : m.elem.length < 2 ^ 32
  elem : ∀ e ∈ m.elem, Fits.elem e
  data_len : m.data.length < 2 ^ 32
  /-- Includes that no data segment is declarative (`Fits.data`). -/
  data : ∀ d ∈ m.data, Fits.data d
  code_len : m.code.length < 2 ^ 32
  code : ∀ c ∈ m.code, c.locals.length ≤ maxLocals ∧ (∀ v ∈ c.locals, Fits.valType v) ∧
    Fits.instrs c.body
  /-- The function and code sections have the same number of entries. -/
  functions_code : m.functions.length = m.code.length

/-! ## Metadata the writer derives -/

/-- The number of imports a group of `Encoding.importGroups` covers. -/
def groupSize : Target.ImportGroup → Nat
  | .single => 1
  | .byModule n | .byModuleAndDesc n => n

/-- The bounds of one import: `u32` name sizes and a description that fits. -/
def ImportFits (i : Target.Import) : Prop :=
  i.module.utf8ByteSize < 2 ^ 32 ∧ i.name.utf8ByteSize < 2 ^ 32 ∧ Fits.importDesc i.desc

/-- The payload of the writer's `name` section: `Binary.nameSection` runs this in a
sub-buffer and frames it as the `name` custom section, unless it is empty. -/
def namePayload (n : Target.Names) (labels : Bool) : Enc Unit := do
  if let some m := n.module then
    let s ← Binary.sub (Binary.name m)
    Binary.byte 0x00; Binary.u32 s.bytes.size "subsection size"; Binary.bytes s.bytes.toList
  Binary.nameSubsection 0x01 n.functions
  Binary.indirectNameSubsection 0x02 n.locals
  if labels then Binary.indirectNameSubsection 0x03 n.labels
  Binary.nameSubsection 0x04 n.types
  Binary.nameSubsection 0x05 n.tables
  Binary.nameSubsection 0x06 n.memories
  Binary.nameSubsection 0x07 n.globals
  Binary.nameSubsection 0x08 n.elem
  Binary.nameSubsection 0x09 n.data
  Binary.indirectNameSubsection 0x0A n.fields
  Binary.nameSubsection 0x0B n.tags

/-! ## Code metadata -/

/-- The hints a table holds for function `f`, by body offset: the lookup `decodeBodies`
makes. -/
def HintTable.hintsOf (t : HintTable) (f : Nat) : List (Nat × Target.Hints Nat) :=
  ((t.hints.find? (·.1 == f)).map (·.2)).getD []

/-- The hint a table holds at function `f`, body offset `off` (the first, as `add` reads
it). -/
def HintTable.look (t : HintTable) (f off : Nat) : Option (Target.Hints Nat) :=
  ((t.hintsOf f).find? (·.1 == off)).map (·.2)

/-- The content of a writer's `metadata.code.*` custom section after its name: what
`Binary.codeMetadataSection` frames. -/
def hintSectionContent (entries : Binary.HintEntries) : Enc Unit :=
  Binary.vec (fun (f, hs) => do
    Binary.u32 f "function index"
    Binary.vec (fun (o, p) => do
      Binary.u32 o "offset"; Binary.u32 p.length "payload size"; Binary.bytes p) hs) entries

/-- The bounds of a section's entries: every count, index, offset and payload size fits a
`u32`. -/
def Fits.hintEntries (es : Binary.HintEntries) : Prop :=
  es.length < 2 ^ 32 ∧ ∀ e ∈ es, e.1 < 2 ^ 32 ∧ e.2.length < 2 ^ 32 ∧
    ∀ x ∈ e.2, x.1 < 2 ^ 32 ∧ x.2.length < 2 ^ 32

/-- The entries as `hintSection` returns them: payloads as byte arrays. -/
def Norm.hintEntries (es : Binary.HintEntries) : List (Nat × List (Nat × ByteArray)) :=
  es.map fun (f, hs) => (f, hs.map fun (o, p) => (o, ⟨p.toArray⟩))

/-- The writer's code metadata, per function: the absolute function index, the hints by
body offset (the `hints` of the function's written body), and the compilation priority.
`Binary.output` builds this list (`indexed`) from the payload's bodies. -/
abbrev CodeHints := List (Nat × List (Nat × Target.Hints Nat) × Option Target.Priority)

/-- The `CodeHints` of the writer's `indexed` list in `Binary.output`: (function index,
code metadata, written body). -/
def writerCodeHints (indexed : List (Nat × Target.CodeMetadata × Binary.Out)) : CodeHints :=
  indexed.map fun (fi, c, o) => (fi, o.hints.toList, c.priority)

/-- The entries of one hint section the writer derives from `L` (`entries` in
`Binary.output`). -/
def codeHintEntries (L : CodeHints) (g : Target.Hints Nat → Option (List UInt8)) :
    Binary.HintEntries :=
  L.filterMap fun (fi, hs, _) =>
    match Binary.hintPayloads hs g with
    | [] => none
    | l => some (fi, l)

/-- The entries of the writer's `compilation_priority` section. -/
def codePriorityEntries (L : CodeHints) : Binary.HintEntries :=
  L.filterMap fun (fi, _, p) => p.map fun p => (fi, [(0, Binary.priorityPayload p)])

/-- The entries the writer gives each code-metadata section. -/
def codeHintSection (L : CodeHints) : String → Binary.HintEntries
  | "metadata.code.branch_hint" => codeHintEntries L Binary.branchPayload
  | "metadata.code.instr_freq" => codeHintEntries L Binary.freqPayload
  | "metadata.code.call_targets" => codeHintEntries L Binary.targetsPayload
  | "metadata.code.compilation_priority" => codePriorityEntries L
  | _ => []

/-- The writer's payload of a hint for a hint section (`none` for other names). -/
def hintPayloadOf : String → Target.Hints Nat → Option (List UInt8)
  | "metadata.code.branch_hint" => Binary.branchPayload
  | "metadata.code.instr_freq" => Binary.freqPayload
  | "metadata.code.call_targets" => Binary.targetsPayload
  | _ => fun _ => none

/-- What a hint section's entry for hint `h` sets in the hint `g` it is merged into: the
section's field of `h`. -/
def copyHint : String → Target.Hints Nat → Target.Hints Nat → Target.Hints Nat
  | "metadata.code.branch_hint", h, g => { g with branch := h.branch }
  | "metadata.code.instr_freq", h, g => { g with freq := h.freq }
  | "metadata.code.call_targets", h, g => { g with targets := h.targets }
  | _, _, g => g

/-- What reading the writer's section `n` for `L` does to a table: append the priorities,
or merge, function by function and offset by offset, the section's field of every hint
that has one. -/
def codeHintStep (L : CodeHints) (n : String) (t : HintTable) : HintTable :=
  if n = "metadata.code.compilation_priority" then
    { t with priorities := t.priorities ++ L.filterMap fun x => x.2.2.map (x.1, ·) }
  else
    L.foldl (fun t x => (x.2.1.filter fun y => (hintPayloadOf n y.2).isSome).foldl
      (fun t y => t.add x.1 y.1 (copyHint n y.2)) t) t

/-- One step of `decodeModule`'s code-metadata loop: read the kept section `n`, if any. -/
def readHintStep (hs : List (String × Nat × ByteArray)) (t : HintTable) (n : String) :
    Except Error HintTable :=
  match hs.find? (·.1 == n) with
  | some (_, base, p) => t.read n base p
  | none => pure t

/-- `decodeModule`'s code-metadata loop: the kept sections `hs` (name, payload offset,
content), read in `hintSectionNames` order from the empty table. -/
def readHintSections (hs : List (String × Nat × ByteArray)) : Except Error HintTable :=
  hintSectionNames.foldlM (readHintStep hs) {}

/-- The bounds of one hint: an `instr_freq` value is a byte, and a `call_targets` list has
`u32` entries and a `u32` payload size. -/
def Fits.hints (h : Target.Hints Nat) : Prop :=
  (∀ v, h.freq = some v → v < 256) ∧
  ∀ l, h.targets = some l → (∀ p ∈ l, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) ∧
    (l.flatMap fun (f, p) => Binary.uleb f ++ Binary.uleb p).length < 2 ^ 32

/-- The bounds of the writer's code metadata: distinct `u32` function indices, at most
`2 ^ 32 - 1` functions; per function, hints at strictly increasing `u32` offsets, fewer
than `2 ^ 32` of them, each fitting; `u32` priorities. -/
def Fits.codeHints (L : CodeHints) : Prop :=
  (L.map (·.1)).Nodup ∧ L.length < 2 ^ 32 ∧
  ∀ x ∈ L, x.1 < 2 ^ 32 ∧ HintsSorted x.2.1 ∧ x.2.1.length < 2 ^ 32 ∧
    (∀ p ∈ x.2.1, p.1 < 2 ^ 32 ∧ Fits.hints p.2) ∧
    ∀ pr, x.2.2 = some pr → pr.compilation < 2 ^ 32 ∧ ∀ q, pr.optimization = some q → q < 2 ^ 32

/-- The hints of function `f` in `L`, by body offset. -/
def CodeHints.hintsOf (L : CodeHints) (f : Nat) : List (Nat × Target.Hints Nat) :=
  ((L.find? (·.1 == f)).map (·.2.1)).getD []

/-- The priority of function `f` in `L`. -/
def CodeHints.priorityOf (L : CodeHints) (f : Nat) : Option Target.Priority :=
  (L.find? (·.1 == f)).bind (·.2.2)

/-- An output whose code metadata keeps every entry but drops the empty hints (`{}`) from
each entry's hint list. The writer gives it the same bytes (`outputBytes_dropEmptyHints`), and
`Norm.code` drops empty hints in the same way. -/
def dropEmptyHints (o : Target.Output) : Target.Output :=
  { o with metadata := { o.metadata with code := o.metadata.code.map fun (k, c) =>
      (k, { c with hints := c.hints.filter (·.2 != {}) }) } }

end Silmaril.Wasm.Wax.Full.Binary.Decode
