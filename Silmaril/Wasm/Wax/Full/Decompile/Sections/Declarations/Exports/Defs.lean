module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.Defs
public import Silmaril.Wasm.Binaryen.Exe.EncodeExportsDefs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations

/-- One optional public name per defined i32 global, independent of the local binding. -/
structure Slot where
  cell : Cell
  name : Option String := none

def Slot.names (g : Slot) := g.name.toList

def names (gs : List Slot) : List String := gs.flatMap Slot.names

/-- The global index counts every preceding slot, including private ones. -/
def atIndex (x : Slot × Nat) : List Wasm.Export :=
  x.1.names.map fun n => ⟨n, .global ⟨Convert.idx x.2⟩⟩

def exportList (gs : List Slot) (k : Nat := 0) : List Wasm.Export :=
  (gs.zipIdx k).flatMap atIndex

def exportCore (ms : List Wasm.MemoryType) (gs : List Slot) : Wasm.Module :=
  { core ms (gs.map Slot.cell) with exports := exportList gs }

structure ExportSite where
  key : Slot × Nat
  decl : Loc := .dummy
  name : Loc := .dummy
  outer : Loc := .dummy
  op : Loc := .dummy
  inner : Loc := .dummy
  value : Loc := .dummy
  attr : Loc := .dummy

open Param

def ExportSite.field (s : ExportSite) : Located (ModuleField Loc) :=
  ⟨.global ⟨Convert.globalName s.key.2, s.name⟩ s.key.1.cell.isMut (some .i32)
    (intLitAt s.key.1.cell.bits s.outer s.op s.inner)
    (s.key.1.names.map fun n => exportNameAt n s.value s.attr), s.decl⟩

def exportAst (ms : List Wasm.MemoryType) (gs : List Slot) : Module Loc :=
  MemPrefix.fields ms 0 ++ gs.zipIdx.map (fun x => ExportSite.field { key := x })

def exportSymbolic (g : Slot) (id : Option String) : Target.Text.ModuleField :=
  .global id ⟨g.cell.isMut, .i32⟩ [.const (.i32 (Literal.intSpelling g.cell.bits))] g.names

def advanceExports (ss : List ExportSite) (st : Lower.FieldState) (C : Lower.FieldCtx) : Lower.FieldState :=
  let rows := ss.map fun s => (Convert.globalName s.key.2, s.key.1.cell.isMut, ValType.i32)
  { st with
    env := { st.env with globals := st.env.globals ++ rows }
    defined := st.defined ++ rows.map (·, C.path)
    out := st.out ++ ss.map fun s => exportSymbolic s.key.1 (some (Convert.globalName s.key.2))
    prov := st.prov ++ ss.map fun _ => .leaf C.run }

def exportText (ms : List MemGlobal.Row) (gs : List (Option String × Slot)) : Target.Text.Module :=
  { fields := ms.map MemGlobal.memory ++ gs.map (fun x => exportSymbolic x.2 x.1) }

def exportLowered (ms : List Wasm.MemoryType) (gs : List Slot) : Target.Text.Module :=
  exportText (ms.zipIdx.map MemPrefix.named)
    (gs.zipIdx.map fun x => (some (Convert.globalName x.2), x.1))

/-- One list per symbolic global. An empty list still occupies a global index. -/
def globalExportGroups (t : Target.Text.Module) : List (List String) :=
  t.fields.filterMap fun
    | .global _ _ _ ex => some ex
    | _ => none

/-- Number the global declarations before concatenating their inline exports. -/
def liftGlobalExports (groups : List (List String)) (k : Nat) : List Target.Export :=
  (groups.zipIdx k).flatMap fun x => x.1.map fun n => ⟨n, .global, x.2⟩

/-- The memory and global counts and encoded vector lengths must fit in u32.
Each UTF-8 export name and the encoded export vector must also fit in u32.
The latter bound implies that the export count fits. -/
def ExportFits (ms : List Wasm.MemoryType) (gs : List Slot) : Prop :=
  Fits ms (gs.map Slot.cell) ∧ (∀ n ∈ names gs, n.utf8ByteSize < 2^32) ∧
    (Wasm.Binaryen.Exe.exportVecBytes (exportList gs)).length < 2^32

def exportBytes (ms : List Wasm.MemoryType) (gs : List Slot) : List UInt8 :=
  bytes ms (gs.map Slot.cell) ++ Wasm.Binaryen.Exe.exportSectionBytes (exportList gs)

end Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations
