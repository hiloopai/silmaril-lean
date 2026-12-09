module

public import Silmaril.Wasm.Modules
public import Silmaril.Wasm.Wax.Full.Compile.Target.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Defs

@[expose] public section

/-! # Wax full lowering, T7: bridge between `Silmaril.Wasm.Module` and the target module

`Silmaril.Wasm.Module` is the repository's certified Core module: the input of
`Binaryen.Exe.encodeModule?` and `Validation.Check.validate?`, the output of
`Binary.Core.Decode.decode?`. `Target.Module` is the binary-instance module of the Wax
0.3.0 target (`Full.Compile.Target.Module`).

The bridge works on the target **payload** (`Target.Module`). The two other parts of a
`Target.Output` do not cross it and are kept beside it unchanged:
`Target.Metadata` (names, `target_features`, hints and compilation priorities) and
`Target.Encoding` (compact-import grouping, label names). Within the payload, the one
thing Core syntax cannot record is whether a table's initializer is written. `Layout`
carries it. The two conversions are

* `toTargetModule : Wasm.Module → Layout → Res Target.Module`, and
* `toCoreModule : Target.Module → Res (Wasm.Module × Layout)`,

and `Bridge.Module.Thms` proves `toCoreModule t = .ok (m, l) ↔ toTargetModule m l = .ok t`.
So the two are exact inverses on the shared representable domain; they are not an
equivalence of the whole target syntax. `Layout.plain m` writes a table initializer only
when it is not the default, as `Binaryen.Exe` does; `toTarget` uses it.

Beyond `Bridge.Instr`, the module-level non-representable cases are:

* an exact function import (custom descriptors) and the limits features (`NonRep.feature`);
* a declarative data segment (`NonRep.layout`: the target's `SegmentMode` admits
  `declare` for data, which the binary format and the writer reject);
* a target module whose function and code sections differ in length, and a layout whose
  lists do not match the module (`NonRep.layout`).
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

/-! ## Imports and exports -/

def toTargetExternType : Wasm.ExternType → Target.ImportDesc
  | .func t => .func false t.toNat
  | .table t => .table (toTargetTableType t)
  | .memory m => .memory (toTargetMem m)
  | .global g => .global (toTargetGlobalType g)
  | .tag t => .tag t.toNat

def toCoreExternType : Target.ImportDesc → Res Wasm.ExternType
  | .func false t => do .ok (.func (← toCoreIdx "type index" t))
  | .func true _ => .error (.feature "exact function import")
  | .table t => do .ok (.table (← toCoreTableType t))
  | .memory l => do .ok (.memory (← toCoreMem l))
  | .global g => do .ok (.global (← toCoreGlobalType g))
  | .tag t => do .ok (.tag (← toCoreIdx "type index" t))

def toTargetImport (i : Wasm.Import) : Target.Import :=
  ⟨i.moduleName, i.name, toTargetExternType i.type⟩

def toCoreImport (i : Target.Import) : Res Wasm.Import := do
  .ok ⟨i.module, i.name, ← toCoreExternType i.desc⟩

def toTargetExport (e : Wasm.Export) : Target.Export :=
  match e.index with
  | .func i => ⟨e.name, .func, i.toNat⟩
  | .table i => ⟨e.name, .table, i.toNat⟩
  | .memory i => ⟨e.name, .memory, i.toNat⟩
  | .global i => ⟨e.name, .global, i.toNat⟩
  | .tag i => ⟨e.name, .tag, i.toNat⟩

def toCoreExport (e : Target.Export) : Res Wasm.Export := do
  let idx ← match e.kind with
    | .func => do .ok (.func (← toCoreIdx "function index" e.index))
    | .table => do .ok (.table (← toCoreIdx "table index" e.index))
    | .memory => do .ok (.memory (← toCoreIdx "memory index" e.index))
    | .global => do .ok (.global (← toCoreIdx "global index" e.index))
    | .tag => do .ok (.tag (← toCoreIdx "tag index" e.index))
  .ok ⟨e.name, idx⟩

/-! ## Definitions -/

/-- Functions: Core keeps a function's type with its body, the target splits them into the
function and code sections. -/
def toTargetFuncs : List Wasm.Func → Res (List Nat × List Target.Code)
  | [] => .ok ([], [])
  | f :: fs => do
    let c : Target.Code := ⟨f.locals.map toTargetVal, ← toTargetInstrs f.body⟩
    let r ← toTargetFuncs fs
    .ok (f.type.toNat :: r.1, c :: r.2)

def toCoreFuncs : List Nat → List Target.Code → Res (List Wasm.Func)
  | [], [] => .ok []
  | t :: ts, c :: cs => do
    let ty ← toCoreIdx "type index" t
    let ls ← mapRes toCoreVal c.locals
    let b ← toCoreInstrs c.body
    let r ← toCoreFuncs ts cs
    .ok (⟨ty, ls, b⟩ :: r)
  | _, _ => .error (.layout "the function and code sections differ in length")

/-- A table whose initializer is the default one for its element type. -/
def tableHasDefaultInit (t : Wasm.Table) : Bool :=
  match t.init with
  | [.refNull h] => h == t.type.element.heap
  | _ => false

/-- A table's initializer. With `abbreviated = true` the target table has none and the
Core table has the implicit `ref.null` of its element type, which is how the binary format
and the Core decoder read a table written without one. -/
def toTargetTableInit (t : Wasm.Table) : Bool → Res (Option (List Target.BInstr))
  | true =>
    if tableHasDefaultInit t then .ok none
    else .error (.layout "an abbreviated table's initializer is not its default")
  | false => do .ok (some (← toTargetInstrs t.init))

def toTargetTable (t : Wasm.Table) (abbreviated : Bool) : Res Target.Table := do
  .ok ⟨toTargetTableType t.type, ← toTargetTableInit t abbreviated⟩

def toCoreTable (t : Target.Table) : Res (Wasm.Table × Bool) := do
  let ty ← toCoreTableType t.type
  match t.init with
  | none => .ok (⟨ty, [.refNull ty.element.heap]⟩, true)
  | some e => do .ok (⟨ty, ← toCoreInstrs e⟩, false)

def toTargetTables : List Wasm.Table → List Bool → Res (List Target.Table)
  | [], [] => .ok []
  | t :: ts, a :: as => do .ok ((← toTargetTable t a) :: (← toTargetTables ts as))
  | _, _ => .error (.layout "the table layout does not match the tables")

def toCoreTables : List Target.Table → Res (List Wasm.Table × List Bool)
  | [] => .ok ([], [])
  | t :: ts => do
    let a ← toCoreTable t
    let r ← toCoreTables ts
    .ok (a.1 :: r.1, a.2 :: r.2)

def toTargetGlobal (g : Wasm.Global) : Res Target.Global := do
  .ok ⟨toTargetGlobalType g.type, ← toTargetInstrs g.init⟩

def toCoreGlobal (g : Target.Global) : Res Wasm.Global := do
  .ok ⟨← toCoreGlobalType g.type, ← toCoreInstrs g.init⟩

def toTargetElem (e : Wasm.Elem) : Res Target.Elem := do
  let init ← mapRes toTargetInstrs e.init
  let mode ← match e.mode with
    | .passive => .ok .passive
    | .declarative => .ok .declare
    | .active x off => do .ok (.active x.toNat (← toTargetInstrs off))
  .ok ⟨toTargetRef e.type, init, mode⟩

def toCoreElem (e : Target.Elem) : Res Wasm.Elem := do
  let ty ← toCoreRef e.type
  let init ← mapRes toCoreInstrs e.init
  let mode ← match e.mode with
    | .passive => .ok .passive
    | .declare => .ok .declarative
    | .active x off => do .ok (.active (← toCoreIdx "table index" x) (← toCoreInstrs off))
  .ok ⟨ty, init, mode⟩

def toTargetData (d : Wasm.Data) : Res Target.Data := do
  let mode ← match d.mode with
    | .passive => .ok .passive
    | .active x off => do .ok (.active x.toNat (← toTargetInstrs off))
  .ok ⟨d.bytes, mode⟩

def toCoreData (d : Target.Data) : Res Wasm.Data := do
  let mode ← match d.mode with
    | .passive => .ok .passive
    | .active x off => do .ok (.active (← toCoreIdx "memory index" x) (← toCoreInstrs off))
    | .declare => .error (.layout "a declarative data segment")
  .ok ⟨d.init, mode⟩

/-! ## Modules -/

/-- What a target payload records beyond its Core module: whether each table's
initializer is written. (Names, `target_features` and code metadata are
`Target.Metadata`; import grouping is `Target.Encoding`. Neither is part of the payload,
so neither crosses the bridge: they stay beside it, unchanged.) -/
structure Layout where
  /-- One flag per table: `true` when the table is written without an initializer. -/
  tableInit : List Bool := []
  deriving Repr, DecidableEq, Inhabited

/-- The layout that writes a table's initializer only when it is not the default. -/
def Layout.plain (m : Wasm.Module) : Layout where
  tableInit := m.tables.map tableHasDefaultInit

def toTargetModule (m : Wasm.Module) (l : Layout) : Res Target.Module := do
  let types ← mapRes toTargetRec m.types
  let fc ← toTargetFuncs m.funcs
  let tables ← toTargetTables m.tables l.tableInit
  let globals ← mapRes toTargetGlobal m.globals
  let elem ← mapRes toTargetElem m.elems
  let data ← mapRes toTargetData m.data
  .ok { types, imports := m.imports.map toTargetImport, functions := fc.1, tables,
        memories := m.memories.map toTargetMem, tags := m.tags.map (·.toNat), globals,
        exports := m.exports.map toTargetExport, start := m.start.map (·.toNat), elem,
        code := fc.2, data }

def toCoreModule (t : Target.Module) : Res (Wasm.Module × Layout) := do
  let types ← mapRes toCoreRec t.types
  let imports ← mapRes toCoreImport t.imports
  let funcs ← toCoreFuncs t.functions t.code
  let tables ← toCoreTables t.tables
  let memories ← mapRes toCoreMem t.memories
  let tags ← mapRes (toCoreIdx "type index") t.tags
  let globals ← mapRes toCoreGlobal t.globals
  let exports ← mapRes toCoreExport t.exports
  let start ← optRes (toCoreIdx "function index") t.start
  let elems ← mapRes toCoreElem t.elem
  let data ← mapRes toCoreData t.data
  .ok ({ types, imports, tags, globals, memories, tables := tables.1, funcs, data, elems, start,
         exports }, { tableInit := tables.2 })

/-- Embed a Core module with no metadata. -/
def toTarget (m : Wasm.Module) : Res Target.Module := toTargetModule m (Layout.plain m)

end Silmaril.Wasm.Wax.Full.Bridge
