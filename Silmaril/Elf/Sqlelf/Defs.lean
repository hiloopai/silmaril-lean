module

public import Silmaril.Semantics.SQLite.Relational.Value.Defs

/-! # SQLELF row shapes

This module records the public row contract of SQLELF at upstream revision
`b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd`.  Rows are lists and preserve duplicates.  Their
order is intentionally unspecified because the upstream generators expose iteration order rather
than a relational ordering contract.  The source type is abstract, so these shapes can be used for
LIEF, the verified ELF AST, or a sub-ELF representation without coupling the API to a parser.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf

open Silmaril.SQLite.Relational (StorageClass)

/-- The twelve tables registered by SQLELF. -/
inductive Schema where
  | dynamicEntries
  | headers
  | instructions
  | sections
  | strings
  | symbols
  | relocations
  | versionRequirements
  | versionDefinitions
  | dwarfDies
  | dwarfDiesGraph
  | dwarfDebugLines
  deriving DecidableEq, Repr

/- The generators are all registered by `register_virtual_tables`. These tags describe
the implementation dependency separately from registration and cache materialization. -/
inductive Backend where
  | lief
  | capstone
  | pyelftools
  deriving DecidableEq, Repr

namespace Schema

def tableName : Schema → String
  | .dynamicEntries => "elf_dynamic_entries"
  | .headers => "elf_headers"
  | .instructions => "elf_instructions"
  | .sections => "elf_sections"
  | .strings => "elf_strings"
  | .symbols => "elf_symbols"
  | .relocations => "elf_relocations"
  | .versionRequirements => "elf_version_requirements"
  | .versionDefinitions => "elf_version_definitions"
  | .dwarfDies => "dwarf_dies"
  | .dwarfDiesGraph => "dwarf_dies_graph"
  | .dwarfDebugLines => "dwarf_debug_lines"

def backend : Schema → Backend
  | .instructions => .capstone
  | .dwarfDies | .dwarfDiesGraph | .dwarfDebugLines => .pyelftools
  | _ => .lief

/-- The SQLELF `CacheFlag` name controlling materialization of a registered generator.
When the flag is absent, the same row type is exposed through its virtual `raw_` table. -/
def cacheFlag : Schema → String
  | .dynamicEntries => "DYNAMIC_ENTRIES"
  | .headers => "HEADERS"
  | .instructions => "INSTRUCTIONS"
  | .sections => "SECTIONS"
  | .strings => "STRINGS"
  | .symbols => "SYMBOLS"
  | .relocations => "RELOCATIONS"
  | .versionRequirements => "VERSION_REQUIREMENTS"
  | .versionDefinitions => "VERSION_DEFINITIONS"
  | .dwarfDies => "DWARF_DIE"
  | .dwarfDiesGraph => "DWARF_DIE_CALL_GRAPH"
  | .dwarfDebugLines => "DWARF_DEBUG_LINES"

end Schema

/-- One emitted SQL value declaration. `storage` records the generated value class. SQLELF
uses APSW virtual modules, so these are not SQLite DDL affinities or constraints. -/
structure SqlColumn where
  name : String
  storage : StorageClass
  nullable : Bool
  deriving DecidableEq, Repr

structure SqlSchema where
  table : Schema
  columns : List SqlColumn
  deriving DecidableEq, Repr

def text (name : String) : SqlColumn := ⟨name, .text, false⟩
def integer (name : String) : SqlColumn := ⟨name, .integer, false⟩
def boolean (name : String) : SqlColumn := ⟨name, .integer, false⟩
def blob (name : String) : SqlColumn := ⟨name, .blob, false⟩
def nullableText (name : String) : SqlColumn := ⟨name, .text, true⟩
def nullableInteger (name : String) : SqlColumn := ⟨name, .integer, true⟩

/-- The declaration order and emitted storage classes of every upstream table. -/
def sqlSchema : Schema → SqlSchema
  | .dynamicEntries => ⟨.dynamicEntries, [text "path", text "tag", integer "value"]⟩
  | .headers =>
      ⟨.headers, [text "path", text "type", text "machine", text "version", integer "entry",
        boolean "is_pie"]⟩
  | .instructions =>
      ⟨.instructions, [text "path", text "section", text "mnemonic", integer "address",
        text "operands", integer "size"]⟩
  | .sections =>
      ⟨.sections, [text "path", text "name", integer "offset", integer "size", text "type",
        blob "content"]⟩
  | .strings => ⟨.strings, [text "path", text "section", text "value", integer "offset"]⟩
  | .symbols =>
      ⟨.symbols, [text "path", text "name", text "demangled_name", boolean "imported",
        boolean "exported", text "section", integer "size", nullableText "version",
        text "type", integer "value"]⟩
  | .relocations =>
      ⟨.relocations, [text "path", integer "addend", integer "info", boolean "is_rela",
        text "purpose", nullableText "section", nullableText "symbol",
        nullableText "symbol_table", text "type"]⟩
  | .versionRequirements =>
      ⟨.versionRequirements, [text "path", text "file", text "name"]⟩
  | .versionDefinitions => ⟨.versionDefinitions, [text "path", text "name", integer "flags"]⟩
  | .dwarfDies =>
      ⟨.dwarfDies, [text "path", text "tag", nullableText "name", nullableInteger "low_pc",
        nullableInteger "high_pc", integer "offset", integer "size", integer "cu_offset"]⟩
  | .dwarfDiesGraph =>
      ⟨.dwarfDiesGraph, [text "path", integer "parent_offset", integer "child_offset"]⟩
  | .dwarfDebugLines =>
      ⟨.dwarfDebugLines, [text "path", text "filename", integer "address", integer "line",
        integer "column", integer "cu_offset"]⟩

structure DynamicEntryRow where
  path : String
  tag : String
  value : Nat
  deriving DecidableEq, Repr

structure HeaderRow where
  path : String
  type : String
  machine : String
  version : String
  entry : Nat
  isPie : Bool
  deriving DecidableEq, Repr

/-- `I` is the instruction decoder's mnemonic domain. SQLELF's concrete specialization uses String. -/
structure InstructionRow (I : Type) where
  path : String
  sectionName : String
  mnemonic : I
  address : Nat
  operands : String
  size : Nat

structure SectionRow where
  path : String
  name : String
  offset : Nat
  size : Nat
  type : String
  content : ByteArray
  deriving DecidableEq

structure StringRow where
  path : String
  sectionName : String
  value : String
  offset : Nat
  deriving DecidableEq, Repr

structure SymbolRow where
  path : String
  name : String
  demangledName : String
  imported : Bool
  exported : Bool
  sectionName : String
  size : Nat
  version : Option String
  type : String
  value : Nat
  deriving DecidableEq, Repr

structure RelocationRow where
  path : String
  addend : Int
  info : Nat
  isRela : Bool
  purpose : String
  sectionName : Option String
  symbol : Option String
  symbolTable : Option String
  type : String
  deriving DecidableEq, Repr

structure VersionRequirementRow where
  path : String
  file : String
  name : String
  deriving DecidableEq, Repr

structure VersionDefinitionRow where
  path : String
  name : String
  flags : Nat
  deriving DecidableEq, Repr

structure DwarfDieRow where
  path : String
  tag : String
  name : Option String
  lowPc : Option Nat
  highPc : Option Nat
  offset : Nat
  size : Nat
  cuOffset : Nat
  deriving DecidableEq, Repr

structure DwarfDiesGraphRow where
  path : String
  parentOffset : Nat
  childOffset : Nat
  deriving DecidableEq, Repr

structure DwarfDebugLineRow where
  path : String
  filename : String
  address : Nat
  line : Int
  column : Int
  cuOffset : Nat
  deriving DecidableEq, Repr

/-- The row type selected by a schema. The instruction type is independent of all other rows. -/
def Row (I : Type) : Schema → Type
  | .dynamicEntries => DynamicEntryRow
  | .headers => HeaderRow
  | .instructions => InstructionRow I
  | .sections => SectionRow
  | .strings => StringRow
  | .symbols => SymbolRow
  | .relocations => RelocationRow
  | .versionRequirements => VersionRequirementRow
  | .versionDefinitions => VersionDefinitionRow
  | .dwarfDies => DwarfDieRow
  | .dwarfDiesGraph => DwarfDiesGraphRow
  | .dwarfDebugLines => DwarfDebugLineRow

/-- Ordered source rows with duplicate rows retained. No ordering or key constraint is promised. -/
abbrev Rows (I : Type) (s : Schema) := List (Row I s)

/-- Independent projections from any ELF representation into the non-instruction SQLELF rows. -/
structure Relations (E : Type) where
  dynamicEntries : E → Rows String .dynamicEntries
  headers : E → Rows String .headers
  sections : E → Rows String .sections
  strings : E → Rows String .strings
  symbols : E → Rows String .symbols
  relocations : E → Rows String .relocations
  versionRequirements : E → Rows String .versionRequirements
  versionDefinitions : E → Rows String .versionDefinitions
  dwarfDies : E → Rows String .dwarfDies
  dwarfDiesGraph : E → Rows String .dwarfDiesGraph
  dwarfDebugLines : E → Rows String .dwarfDebugLines

/-- Instruction rows are separate so only the mnemonic domain is abstract. -/
structure InstructionRelation (E I : Type) where
  instructions : E → Rows I .instructions

/-- Membership is the stable row-presence observation for a representation. -/
def RowPresent {I : Type} {s : Schema} (rows : Rows I s) (row : Row I s) : Prop := row ∈ rows

end Silmaril.Elf.Sqlelf
