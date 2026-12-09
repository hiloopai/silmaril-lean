module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Text.Defs
public import Silmaril.Wasm.Tools.Wast.Json.Defs

@[expose] public section

/-! # Wax full lowering: resolving the text instance to the binary instance

The instruction-level part of `src/lib-wasm/text_to_binary.ml` of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`): symbolic indices and labels become
numbers, value-type aliases are expanded, type uses become type indices (appending an
implicit function type when no existing one matches), and literal constants become bit
patterns. The result is `Target.BInstr`, which `Binary.Encode` writes.

The index spaces (`Env`) come from the module's fields. Building them, and placing the
implicit types in the type section, belong to the module shape (track T2); this file
takes them as inputs. Upstream's numbering is reproduced by the caller passing the
spaces upstream's pass 1 builds and threading one `TypeUses` state through the module
in upstream's order (imports, function declarations, then bodies).

## Type uses

* A block type is first normalized as upstream's parser does (`block_type` in
  `parser.mly`): an empty signature is the empty block type, a signature with one
  result and no parameters is that value type. `normBlockType` is idempotent and leaves
  the compiler's own block types (`To_wasm.blocktype`) unchanged.
* A type use with an index resolves to that index. When it also has an inline
  signature, the signature must equal the indexed type's (`Env.funcTypes`), as the
  WebAssembly text format requires; upstream ignores the signature instead.
* A type use with only a signature reuses the first matching type of `TypeUses.known`
  (upstream's `type_map`: explicit singleton, final, supertype-free function types, then
  the implicit ones), or else appends a new implicit type.

## Literals

Constants are read with the WebAssembly text format's literal relations through
`Tools.Wast.Json`: `intLit?` (sound for `Text.IN`) and `floatLitFast?` (sound for
`Text.FN`). Upstream uses its own number parser (`Number_parsing`) instead. It also accepts
float literals the text format rejects — a magnitude beyond the range, which becomes
infinity, and NaN payloads of zero or too wide, which are masked — and so does this
resolver, only for those literals (`referenceFloatBits?`).

## Differences from upstream

Upstream raises on several inputs; here they are errors: an unknown identifier, label,
field or alias, an unreadable literal. A type use with neither index nor signature is the
empty signature, as in the text format (upstream's parser fills it in; its resolver
would assert).
These checks are stricter than upstream: a symbolic name bound twice in one space is an
error (upstream silently takes the last binding), and so is a mismatched inline
signature. Numeric indices are passed through unchecked, as upstream does; checking
them is validation's job.
-/

namespace Silmaril.Wasm.Wax.Full.Resolve

open Target

/-- An index space: the optional symbolic name of each index, in index order. -/
abbrev Space := Array (Option String)

/-- Resolve an index in a space. -/
def Space.resolve (sp : Space) (what : String) : TIdx → Except String Nat
  | .num n => pure n
  | .id s =>
    match (sp.toList.zipIdx.filter (·.1 == some s)).map (·.2) with
    | [i] => pure i
    | [] => throw s!"unknown {what} ${s}"
    | _ => throw s!"{what} ${s} is bound more than once"

/-- The binding context of one function body. -/
structure Env where
  types : Space := #[]
  funcs : Space := #[]
  tables : Space := #[]
  memories : Space := #[]
  globals : Space := #[]
  tags : Space := #[]
  datas : Space := #[]
  elems : Space := #[]
  locals : Space := #[]
  /-- The field names of each struct type, by type index. -/
  fields : List (Nat × Space) := []
  /-- Value-type aliases `(@type $a t)`. -/
  aliases : List (String × TValType) := []
  /-- The function types defined so far, by type index, for checking inline signatures. -/
  funcTypes : List (Nat × BFuncType) := []
  deriving Inhabited

/-- The type-use state: the next free type index, the function types a signature may
reuse, and the implicit types appended so far, in order. -/
structure TypeUses where
  next : Nat
  known : List (BFuncType × Nat) := []
  added : Array BFuncType := #[]
  deriving Inhabited

/-- Upstream's starting `type_map`: the first index of each explicitly defined function
type that is alone in its group, final and without a supertype. -/
def TypeUses.ofTypes (count : Nat) (eligible : List (Nat × BFuncType)) : TypeUses :=
  { next := count,
    known := eligible.foldl (fun acc (i, f) =>
      if acc.any (·.1 == f) then acc else acc ++ [(f, i)]) [] }

abbrev RM := StateT TypeUses (Except String)

/-! ## Types -/

def heapType (env : Env) : Target.HeapType TIdx → Except String (Target.HeapType Nat)
  | .func => pure .func | .noFunc => pure .noFunc | .exn => pure .exn
  | .noExn => pure .noExn | .cont => pure .cont | .noCont => pure .noCont
  | .extern => pure .extern | .noExtern => pure .noExtern | .any => pure .any
  | .eq => pure .eq | .i31 => pure .i31 | .struct => pure .struct
  | .array => pure .array | .none => pure .none
  | .type i => .type <$> env.types.resolve "type" i
  | .exact i => .exact <$> env.types.resolve "type" i

def refType (env : Env) (r : Target.RefType TIdx) : Except String (Target.RefType Nat) := do
  pure ⟨r.nullable, ← heapType env r.typ⟩

/-- A value type, expanding aliases. An alias may name another alias; the expansion
depth is bounded by the number of aliases, so a cyclic definition is an error. -/
def valTypeFuel (env : Env) : Nat → TValType → Except String BValType
  | _, .i32 => pure .i32 | _, .i64 => pure .i64 | _, .f32 => pure .f32
  | _, .f64 => pure .f64 | _, .v128 => pure .v128
  | _, .ref r => .ref <$> refType env r
  | 0, .alias a => throw s!"type alias ${a} is cyclic"
  | n + 1, .alias a =>
    match env.aliases.find? (·.1 == a) with
    | some (_, t) => valTypeFuel env n t
    | none => throw s!"unknown type alias ${a}"

def valType (env : Env) (t : TValType) : Except String BValType :=
  valTypeFuel env (env.aliases.length + 1) t

/-- A function type, dropping parameter names (the binary instance has none). -/
def funcType (env : Env) (f : TFuncType) : Except String BFuncType := do
  let ps ← f.params.mapM fun (_, t) => do pure ((none : Option String), ← valType env t)
  let rs ← f.results.mapM (valType env)
  pure ⟨ps, rs⟩

/-- `resolve_func_type`: the index of a signature, appending an implicit type when no
known one matches. -/
def internFuncType (f : BFuncType) : RM Nat := do
  let st ← get
  match st.known.find? (·.1 == f) with
  | some (_, i) => pure i
  | none =>
    let i := st.next
    set { st with next := i + 1, known := st.known ++ [(f, i)], added := st.added.push f }
    pure i

/-- A type use as a type index. -/
def typeUse (env : Env) (t : TTypeUse) : RM Nat := do
  match t.1, t.2 with
  | some i, none => liftM (env.types.resolve "type" i)
  | some i, some s =>
    let n ← liftM (env.types.resolve "type" i)
    let f ← liftM (funcType env s)
    match env.funcTypes.find? (·.1 == n) with
    | some (_, g) =>
      if g == f then pure n
      else throw s!"inline signature does not match type {n}"
    | none => throw s!"type {n} is not a known function type"
  | none, some s => internFuncType (← liftM (funcType env s))
  | none, none => internFuncType ⟨#[], #[]⟩
where
  liftM {α : Type} (e : Except String α) : RM α := StateT.lift e

/-- `block_type` of `parser.mly`: the abbreviated forms of a block's type use. -/
def normBlockType : Option (Target.BlockType Spelling.text) → Option (Target.BlockType Spelling.text)
  | some (.typeUse (none, some s)) =>
    if s.params.isEmpty then
      match s.results.toList with
      | [] => none
      | [t] => some (.valType t)
      | _ => some (.typeUse (none, some s))
    else some (.typeUse (none, some s))
  | some (.typeUse (none, none)) => none
  | bt => bt

def blockType (env : Env) (bt : Option (Target.BlockType Spelling.text)) :
    RM (Option (Target.BlockType Spelling.binary)) :=
  match normBlockType bt with
  | none => pure none
  | some (.valType t) => do pure (some (.valType (← StateT.lift (valType env t))))
  | some (.typeUse t) => do pure (some (.typeUse (← typeUse env t)))

/-! ## Literals -/

def intBits (n : Nat) (lit : String) : Except String Nat :=
  match Silmaril.Wasm.Tools.Wast.intLit? n lit with
  | some b => pure b.toNat
  | none => throw s!"not an i{n} literal: {lit}"

/-- The reference compiler's reading of a float literal the WebAssembly text format rejects
(`Number_parsing.float64` and `float32_bits`): a finite magnitude beyond the format's range
is infinity (OCaml `float_of_string`), and a NaN payload is masked to the significand
width, so `nan:0x0`, and a payload of `2^52` for `f64`, are infinity. `none` when the
literal is not even syntactically a float. -/
def referenceFloatBits? (t : Silmaril.Wasm.FloatType) (lit : String) : Option Nat := do
  let (sg, mag) := Silmaril.Wasm.Tools.Wast.signSplit lit.toList
  let sign ← (Silmaril.Wasm.Text.ValuesExamples.signCands sg).head?
  let v ← Silmaril.Wasm.Tools.Wast.fmagFast? mag
  let inf := Silmaril.Wasm.Text.infBits t
  let bits := match v with
    | .nanPayload n => inf + n % 2 ^ Silmaril.Wasm.Text.signifBits t
    | v => (Silmaril.Wasm.Text.magBits t v).getD inf
  pure (if sign = -1 then bits + 2 ^ (t.width - 1) else bits)

/-- A float literal's bits. A literal the text format accepts is read by `floatLitFast?`,
which is sound for `Text.FN`. Only where that reader rejects does the reference
compiler's reading apply (`referenceFloatBits?`): overflow to infinity and masked NaN
payloads, which the reference accepts in Wax source. -/
def floatBits (t : Silmaril.Wasm.FloatType) (lit : String) : Except String Nat :=
  match Silmaril.Wasm.Tools.Wast.floatLitFast? t lit with
  | some b => pure b.toNat
  | none =>
    match referenceFloatBits? t lit with
    | some b => pure b
    | none => throw s!"not a floating-point literal: {lit}"

def const : TConst → Except String BConst
  | .i32 l => do pure (.i32 (← intBits 32 l).toUInt32)
  | .i64 l => do pure (.i64 (← intBits 64 l).toUInt64)
  | .f32 l => do pure (.f32 (← floatBits .f32 l).toUInt32)
  | .f64 l => do pure (.f64 (← floatBits .f64 l).toUInt64)

/-- `n` little-endian bytes of `v`. -/
def le (n v : Nat) : List UInt8 := (List.range n).map fun i => (v / 256 ^ i % 256).toUInt8

/-- Data runs and instructions share the layout but read packed lanes differently. -/
def v128WithPacked (packed : Nat → String → Except String Nat) (v : TV128) :
    Except String ByteArray := do
  let (lanes, width, read) : Nat × Nat × (String → Except String Nat) :=
    match v.shape with
    | .i8x16 => (16, 1, packed 8) | .i16x8 => (8, 2, packed 16)
    | .i32x4 => (4, 4, intBits 32) | .i64x2 => (2, 8, intBits 64)
    | .f32x4 => (4, 4, floatBits .f32) | .f64x2 => (2, 8, floatBits .f64)
  unless v.lanes.length = lanes do
    throw s!"v128 literal needs {lanes} components, has {v.lanes.length}"
  let bytes ← v.lanes.mapM fun c => do pure (le width (← read c))
  pure ⟨bytes.flatten.toArray⟩

/-- `V128.to_string`: the sixteen little-endian bytes of a `v128.const`. -/
def v128 (v : TV128) : Except String ByteArray := v128WithPacked intBits v

/-- The sixteen lane indices of `i8x16.shuffle`. -/
def shuffleLanes (v : TV128) : Except String ByteArray := do
  unless v.shape = .i8x16 && v.lanes.length = 16 do
    throw "i8x16.shuffle needs sixteen lane indices"
  let ls ← v.lanes.mapM fun c =>
    match Silmaril.Wasm.Tools.Wast.natLit? 8 c with
    | some n => pure n.toUInt8
    | none => throw s!"not a lane index: {c}"
  pure ⟨ls.toArray⟩

/-! ## Instructions -/

/-- The label stack, innermost first. -/
abbrev Labels := List (Option String)

def label (ls : Labels) : TIdx → Except String Nat
  | .num n => pure n
  | .id s =>
    match ls.idxOf? (some s) with
    | some d => pure d
    | none => throw s!"unknown label ${s}"

def catchClause (env : Env) (ls : Labels) : Catch Spelling.text → Except String (Catch Spelling.binary)
  | .catch t l => do pure (.catch (← env.tags.resolve "tag" t) (← label ls l))
  | .catchRef t l => do pure (.catchRef (← env.tags.resolve "tag" t) (← label ls l))
  | .catchAll l => do pure (.catchAll (← label ls l))
  | .catchAllRef l => do pure (.catchAllRef (← label ls l))

def onClause (env : Env) (ls : Labels) :
    OnClause Spelling.text → Except String (OnClause Spelling.binary)
  | .onLabel t l => do pure (.onLabel (← env.tags.resolve "tag" t) (← label ls l))
  | .onSwitch t => do pure (.onSwitch (← env.tags.resolve "tag" t))

def field (env : Env) (t : Nat) : TIdx → Except String Nat
  | .num n => pure n
  | .id s =>
    match env.fields.find? (·.1 == t) with
    | some (_, sp) => sp.resolve "field" (.id s)
    | none => throw s!"unknown field ${s}"

def hints (env : Env) (h : Hints TIdx) : Except String (Hints Nat) := do
  let targets ← match h.targets with
    | none => pure none
    | some ts => do pure (some (← ts.mapM fun (f, p) => do
        pure (← env.funcs.resolve "function" f, p)))
  pure { branch := h.branch, freq := h.freq, targets }

mutual

/-- One instruction, under the label stack `ls`. -/
def instr (env : Env) (ls : Labels) : TInstr → RM BInstr
  | .block l bt body => do
    pure (.block () (← blockType env bt) (← instrs env (l :: ls) body))
  | .loop l bt body => do
    pure (.loop () (← blockType env bt) (← instrs env (l :: ls) body))
  | .if l bt th el => do
    pure (.if () (← blockType env bt) (← instrs env (l :: ls) th) (← instrs env (l :: ls) el))
  | .tryTable l bt cs body => do
    let bt ← blockType env bt
    let cs ← lift (cs.mapM (catchClause env ls))
    pure (.tryTable () bt cs (← instrs env (l :: ls) body))
  | .try l bt body cs ca => do
    let bt ← blockType env bt
    let body ← instrs env (l :: ls) body
    let cs ← legacyCatches env (l :: ls) cs
    let ca ← match ca with
      | none => pure none
      | some b => some <$> instrs env (l :: ls) b
    pure (.try () bt body cs ca)
  | .hinted h i => do pure (.hinted (← lift (hints env h)) (← instr env ls i))
  | .callIndirect tb t => do
    pure (.callIndirect (← lift (env.tables.resolve "table" tb)) (← typeUse env t))
  | .returnCallIndirect tb t => do
    pure (.returnCallIndirect (← lift (env.tables.resolve "table" tb)) (← typeUse env t))
  | i => lift (plain env ls i)
where
  lift {α : Type} (e : Except String α) : RM α := StateT.lift e

def instrs (env : Env) (ls : Labels) : List TInstr → RM (List BInstr)
  | [] => pure []
  | i :: is => do pure ((← instr env ls i) :: (← instrs env ls is))

def legacyCatches (env : Env) (ls : Labels) :
    List (TIdx × List TInstr) → RM (List (Nat × List BInstr))
  | [] => pure []
  | (t, b) :: cs => do
    let t ← StateT.lift (env.tags.resolve "tag" t)
    pure ((t, ← instrs env ls b) :: (← legacyCatches env ls cs))

/-- An instruction without nested instructions or type uses. -/
def plain (env : Env) (ls : Labels) : TInstr → Except String BInstr
  | .unreachable => pure .unreachable | .nop => pure .nop
  | .throw t => .throw <$> tag t | .throwRef => pure .throwRef
  | .contNew t => .contNew <$> ty t
  | .contBind a b => do pure (.contBind (← ty a) (← ty b))
  | .suspend t => .suspend <$> tag t
  | .resume t on => do pure (.resume (← ty t) (← on.mapM (onClause env ls)))
  | .resumeThrow t g on => do
    pure (.resumeThrow (← ty t) (← tag g) (← on.mapM (onClause env ls)))
  | .resumeThrowRef t on => do pure (.resumeThrowRef (← ty t) (← on.mapM (onClause env ls)))
  | .switch t g => do pure (.switch (← ty t) (← tag g))
  | .br l => .br <$> label ls l
  | .brIf l => .brIf <$> label ls l
  | .brTable lbls d => do pure (.brTable (← lbls.mapM (label ls)) (← label ls d))
  | .brOnNull l => .brOnNull <$> label ls l
  | .brOnNonNull l => .brOnNonNull <$> label ls l
  | .brOnCast l a b => do pure (.brOnCast (← label ls l) (← refType env a) (← refType env b))
  | .brOnCastFail l a b => do
    pure (.brOnCastFail (← label ls l) (← refType env a) (← refType env b))
  | .brOnCastDescEq l a b => do
    pure (.brOnCastDescEq (← label ls l) (← refType env a) (← refType env b))
  | .brOnCastDescEqFail l a b => do
    pure (.brOnCastDescEqFail (← label ls l) (← refType env a) (← refType env b))
  | .return => pure .return
  | .call f => .call <$> fn f
  | .callRef t => .callRef <$> ty t
  | .returnCall f => .returnCall <$> fn f
  | .returnCallRef t => .returnCallRef <$> ty t
  | .drop => pure .drop
  | .select none => pure (.select none)
  | .select (some ts) => do pure (.select (some (← ts.mapM (valType env))))
  | .localGet x => .localGet <$> env.locals.resolve "local" x
  | .localSet x => .localSet <$> env.locals.resolve "local" x
  | .localTee x => .localTee <$> env.locals.resolve "local" x
  | .globalGet x => .globalGet <$> env.globals.resolve "global" x
  | .globalSet x => .globalSet <$> env.globals.resolve "global" x
  | .load m a t => do pure (.load (← mem m) a t)
  | .loadS m a t w s => do pure (.loadS (← mem m) a t w s)
  | .store m a t => do pure (.store (← mem m) a t)
  | .storeS m a t w => do pure (.storeS (← mem m) a t w)
  | .atomic m op a => do pure (.atomic (← mem m) op a)
  | .atomicFence => pure .atomicFence
  | .memorySize m => .memorySize <$> mem m
  | .memoryGrow m => .memoryGrow <$> mem m
  | .memoryFill m => .memoryFill <$> mem m
  | .memoryCopy a b => do pure (.memoryCopy (← mem a) (← mem b))
  | .memoryInit m d => do pure (.memoryInit (← mem m) (← env.datas.resolve "data segment" d))
  | .dataDrop d => .dataDrop <$> env.datas.resolve "data segment" d
  | .tableGet t => .tableGet <$> tbl t
  | .tableSet t => .tableSet <$> tbl t
  | .tableSize t => .tableSize <$> tbl t
  | .tableGrow t => .tableGrow <$> tbl t
  | .tableFill t => .tableFill <$> tbl t
  | .tableCopy a b => do pure (.tableCopy (← tbl a) (← tbl b))
  | .tableInit t e => do pure (.tableInit (← tbl t) (← env.elems.resolve "element segment" e))
  | .elemDrop e => .elemDrop <$> env.elems.resolve "element segment" e
  | .refNull h => .refNull <$> heapType env h
  | .refFunc f => .refFunc <$> fn f
  | .refIsNull => pure .refIsNull | .refAsNonNull => pure .refAsNonNull
  | .refEq => pure .refEq
  | .refTest r => .refTest <$> refType env r
  | .refCast r => .refCast <$> refType env r
  | .refCastDescEq r => .refCastDescEq <$> refType env r
  | .refGetDesc t => .refGetDesc <$> ty t
  | .structNew t => .structNew <$> ty t
  | .structNewDefault t => .structNewDefault <$> ty t
  | .structNewDesc t => .structNewDesc <$> ty t
  | .structNewDefaultDesc t => .structNewDefaultDesc <$> ty t
  | .structGet s t f => do
    let t ← ty t
    pure (.structGet s t (← field env t f))
  | .structSet t f => do
    let t ← ty t
    pure (.structSet t (← field env t f))
  | .arrayNew t => .arrayNew <$> ty t
  | .arrayNewDefault t => .arrayNewDefault <$> ty t
  | .arrayNewFixed t n => do pure (.arrayNewFixed (← ty t) n)
  | .arrayNewData t d => do pure (.arrayNewData (← ty t) (← env.datas.resolve "data segment" d))
  | .arrayNewElem t e => do
    pure (.arrayNewElem (← ty t) (← env.elems.resolve "element segment" e))
  | .arrayGet s t => .arrayGet s <$> ty t
  | .arraySet t => .arraySet <$> ty t
  | .arrayLen => pure .arrayLen
  | .arrayFill t => .arrayFill <$> ty t
  | .arrayCopy a b => do pure (.arrayCopy (← ty a) (← ty b))
  | .arrayInitData t d => do
    pure (.arrayInitData (← ty t) (← env.datas.resolve "data segment" d))
  | .arrayInitElem t e => do
    pure (.arrayInitElem (← ty t) (← env.elems.resolve "element segment" e))
  | .refI31 => pure .refI31
  | .i31Get s => pure (.i31Get s)
  | .const c => .const <$> const c
  | .binOp op => pure (.binOp op)
  | .unOp op => pure (.unOp op)
  | .add128 => pure .add128 | .sub128 => pure .sub128
  | .mulWide s => pure (.mulWide s)
  | .vecConst v => .vecConst <$> v128 v
  | .vecUnOp op => pure (.vecUnOp op)
  | .vecBinOp op => pure (.vecBinOp op)
  | .vecTest op => pure (.vecTest op)
  | .vecShift op => pure (.vecShift op)
  | .vecBitmask s => pure (.vecBitmask s)
  | .vecTernOp op => pure (.vecTernOp op)
  | .vecBitselect => pure .vecBitselect
  | .vecLoad m op a => do pure (.vecLoad (← mem m) op a)
  | .vecStore m a => do pure (.vecStore (← mem m) a)
  | .vecLoadLane m w a lane => do pure (.vecLoadLane (← mem m) w a lane)
  | .vecStoreLane m w a lane => do pure (.vecStoreLane (← mem m) w a lane)
  | .vecLoadSplat m w a => do pure (.vecLoadSplat (← mem m) w a)
  | .vecExtract s sg lane => pure (.vecExtract s sg lane)
  | .vecReplace s lane => pure (.vecReplace s lane)
  | .vecSplat s => pure (.vecSplat s)
  | .vecShuffle v => .vecShuffle <$> shuffleLanes v
  | .i32WrapI64 => pure .i32WrapI64
  | .i64ExtendI32 s => pure (.i64ExtendI32 s)
  | .f32DemoteF64 => pure .f32DemoteF64 | .f64PromoteF32 => pure .f64PromoteF32
  | .externConvertAny => pure .externConvertAny
  | .anyConvertExtern => pure .anyConvertExtern
  | .ifAnnotation .. => throw "conditional annotations cannot be emitted to the binary format"
  | .sugar .. => throw "(@string …)/(@char …) must be expanded first (SugarExpand.expandChecked)"
  | .block .. | .loop .. | .if .. | .tryTable .. | .try .. | .hinted ..
  | .callIndirect .. | .returnCallIndirect .. => throw "not a plain instruction"
where
  ty (i : TIdx) : Except String Nat := env.types.resolve "type" i
  tag (i : TIdx) : Except String Nat := env.tags.resolve "tag" i
  fn (i : TIdx) : Except String Nat := env.funcs.resolve "function" i
  mem (i : TIdx) : Except String Nat := env.memories.resolve "memory" i
  tbl (i : TIdx) : Except String Nat := env.tables.resolve "table" i

end

/-- Resolve a function body: its instructions and the type-use state after them. -/
def resolveBody (env : Env) (st : TypeUses) (is : List TInstr) :
    Except String (List BInstr × TypeUses) :=
  (instrs env [] is).run st

end Silmaril.Wasm.Wax.Full.Resolve
