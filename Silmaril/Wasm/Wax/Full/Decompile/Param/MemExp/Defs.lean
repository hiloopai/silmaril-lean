module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Defs

@[expose] public section

/-! # One exported plain memory field: text, tokens and target

The production renderer prints a field's attributes before it, so a plain defined memory with one
export is the attribute line `#[export = "name"]` (any name; the string literal escapes bytes as
needed), then `memory x: at [lo];` or `memory x: at [lo, hi];`. These definitions name that text,
its token kinds and the field it parses to, as a `FieldSeg` for the field round-trip contract
(`FieldRoundTrip.FieldRT`). They reuse `MemPlain`'s memory line and `ExportGlobalParse`'s and
`ExportGlobalRoundTrip`'s attribute line. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemExp

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse (exportToks)
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip (exportText)

/-- The rendered exported memory: the attribute line, then the memory line. -/
def memExpText (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) : String :=
  exportText name ++ memText x a lo hi

/-- The token kinds of the exported memory. -/
def memExpToks (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    List Token :=
  exportToks name ++ memToks x a lo hi

/-- The exported plain memory field, at `Loc.dummy`, with the one attribute production
`Convert.exportAttrs` writes for the export `name`. -/
def memExpTarget (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    Located (ModuleField Loc) :=
  ⟨.memory ⟨x, Loc.dummy⟩ a (some (lo, hi)) none false [] [Convert.stringAttr "export" name],
    Loc.dummy⟩

/-- The exported memory as a field segment. The cursor fuel offset is `5`. -/
def memExpSeg (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) : FieldSeg :=
  ⟨memExpToks name x a lo hi, 5, memExpTarget name x a lo hi⟩

/-- The Core module with exactly one defined memory, of type `mt`, exported once as `name` (export
index `0`, memory index `0`), and nothing else: no types, functions, imports or data. -/
def memExpMod (mt : Silmaril.Wasm.MemoryType) (name : String) : Silmaril.Wasm.Module :=
  { memories := [mt], exports := [⟨name, .memory ⟨0⟩⟩] }

/-- The Wax field production `Convert` writes for that memory: `m_0`, with `mt`'s limits and the
export attribute for `name`. -/
def memExpModTarget (mt : Silmaril.Wasm.MemoryType) (name : String) : Located (ModuleField Loc) :=
  memExpTarget name "m_0" (waxAddr mt.address) (UInt64.ofNat mt.limits.min.val)
    (mt.limits.max.map fun x => UInt64.ofNat x.val)

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemExp
