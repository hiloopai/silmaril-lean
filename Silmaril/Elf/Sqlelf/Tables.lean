module

public import Mathlib.Logic.Equiv.Defs
public import Silmaril.Elf.Sqlelf.Defs

/-! # SQLELF named table wrappers

This module exposes one distinct Lean structure for each of the twelve SQLELF tables, together
with a named equivalence (`Equiv`) between each table structure and its matching dependent `Rows`
type.

Every table structure takes a uniform instruction-mnemonic domain parameter `I : Type`. For
`InstructionsTable I`, `I` flows through to `InstructionRow I`; for the other eleven tables, `I` is
a phantom parameter retained so all twelve tables share the same `Type → Type` family shape (for
example, `DynamicEntriesTable String ≃ Rows String .dynamicEntries`).

Each wrapper stores only the upstream `Rows` list, preserving row shape and multiplicity with no
extra metadata.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf

/-- Wrapper for the `elf_dynamic_entries` table. `I` is phantom for uniform table parameterization. -/
structure DynamicEntriesTable (I : Type) where
  rows : Rows I .dynamicEntries

/-- Wrapper for the `elf_headers` table. `I` is phantom for uniform table parameterization. -/
structure HeadersTable (I : Type) where
  rows : Rows I .headers

/-- Wrapper for the `elf_instructions` table with instruction-mnemonic domain `I`. -/
structure InstructionsTable (I : Type) where
  rows : Rows I .instructions

/-- Wrapper for the `elf_sections` table. `I` is phantom for uniform table parameterization. -/
structure SectionsTable (I : Type) where
  rows : Rows I .sections

/-- Wrapper for the `elf_strings` table. `I` is phantom for uniform table parameterization. -/
structure StringsTable (I : Type) where
  rows : Rows I .strings

/-- Wrapper for the `elf_symbols` table. `I` is phantom for uniform table parameterization. -/
structure SymbolsTable (I : Type) where
  rows : Rows I .symbols

/-- Wrapper for the `elf_relocations` table. `I` is phantom for uniform table parameterization. -/
structure RelocationsTable (I : Type) where
  rows : Rows I .relocations

/-- Wrapper for the `elf_version_requirements` table. `I` is phantom for uniform table parameterization. -/
structure VersionRequirementsTable (I : Type) where
  rows : Rows I .versionRequirements

/-- Wrapper for the `elf_version_definitions` table. `I` is phantom for uniform table parameterization. -/
structure VersionDefinitionsTable (I : Type) where
  rows : Rows I .versionDefinitions

/-- Wrapper for the `dwarf_dies` table. `I` is phantom for uniform table parameterization. -/
structure DwarfDiesTable (I : Type) where
  rows : Rows I .dwarfDies

/-- Wrapper for the `dwarf_dies_graph` table. `I` is phantom for uniform table parameterization. -/
structure DwarfDiesGraphTable (I : Type) where
  rows : Rows I .dwarfDiesGraph

/-- Wrapper for the `dwarf_debug_lines` table. `I` is phantom for uniform table parameterization. -/
structure DwarfDebugLinesTable (I : Type) where
  rows : Rows I .dwarfDebugLines

/-- Equivalence between `DynamicEntriesTable I` and `Rows I .dynamicEntries`. -/
def DynamicEntriesTable.rowsEquiv (I : Type) :
    DynamicEntriesTable I ≃ Rows I .dynamicEntries where
  toFun := DynamicEntriesTable.rows
  invFun := DynamicEntriesTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Equivalence between `HeadersTable I` and `Rows I .headers`. -/
def HeadersTable.rowsEquiv (I : Type) :
    HeadersTable I ≃ Rows I .headers where
  toFun := HeadersTable.rows
  invFun := HeadersTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Equivalence between `InstructionsTable I` and `Rows I .instructions`. -/
def InstructionsTable.rowsEquiv (I : Type) :
    InstructionsTable I ≃ Rows I .instructions where
  toFun := InstructionsTable.rows
  invFun := InstructionsTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Equivalence between `SectionsTable I` and `Rows I .sections`. -/
def SectionsTable.rowsEquiv (I : Type) :
    SectionsTable I ≃ Rows I .sections where
  toFun := SectionsTable.rows
  invFun := SectionsTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Equivalence between `StringsTable I` and `Rows I .strings`. -/
def StringsTable.rowsEquiv (I : Type) :
    StringsTable I ≃ Rows I .strings where
  toFun := StringsTable.rows
  invFun := StringsTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Equivalence between `SymbolsTable I` and `Rows I .symbols`. -/
def SymbolsTable.rowsEquiv (I : Type) :
    SymbolsTable I ≃ Rows I .symbols where
  toFun := SymbolsTable.rows
  invFun := SymbolsTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Equivalence between `RelocationsTable I` and `Rows I .relocations`. -/
def RelocationsTable.rowsEquiv (I : Type) :
    RelocationsTable I ≃ Rows I .relocations where
  toFun := RelocationsTable.rows
  invFun := RelocationsTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Equivalence between `VersionRequirementsTable I` and `Rows I .versionRequirements`. -/
def VersionRequirementsTable.rowsEquiv (I : Type) :
    VersionRequirementsTable I ≃ Rows I .versionRequirements where
  toFun := VersionRequirementsTable.rows
  invFun := VersionRequirementsTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Equivalence between `VersionDefinitionsTable I` and `Rows I .versionDefinitions`. -/
def VersionDefinitionsTable.rowsEquiv (I : Type) :
    VersionDefinitionsTable I ≃ Rows I .versionDefinitions where
  toFun := VersionDefinitionsTable.rows
  invFun := VersionDefinitionsTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Equivalence between `DwarfDiesTable I` and `Rows I .dwarfDies`. -/
def DwarfDiesTable.rowsEquiv (I : Type) :
    DwarfDiesTable I ≃ Rows I .dwarfDies where
  toFun := DwarfDiesTable.rows
  invFun := DwarfDiesTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Equivalence between `DwarfDiesGraphTable I` and `Rows I .dwarfDiesGraph`. -/
def DwarfDiesGraphTable.rowsEquiv (I : Type) :
    DwarfDiesGraphTable I ≃ Rows I .dwarfDiesGraph where
  toFun := DwarfDiesGraphTable.rows
  invFun := DwarfDiesGraphTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Equivalence between `DwarfDebugLinesTable I` and `Rows I .dwarfDebugLines`. -/
def DwarfDebugLinesTable.rowsEquiv (I : Type) :
    DwarfDebugLinesTable I ≃ Rows I .dwarfDebugLines where
  toFun := DwarfDebugLinesTable.rows
  invFun := DwarfDebugLinesTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- The named table wrapper selected by a schema. -/
def Table (I : Type) : Schema → Type
  | .dynamicEntries => DynamicEntriesTable I
  | .headers => HeadersTable I
  | .instructions => InstructionsTable I
  | .sections => SectionsTable I
  | .strings => StringsTable I
  | .symbols => SymbolsTable I
  | .relocations => RelocationsTable I
  | .versionRequirements => VersionRequirementsTable I
  | .versionDefinitions => VersionDefinitionsTable I
  | .dwarfDies => DwarfDiesTable I
  | .dwarfDiesGraph => DwarfDiesGraphTable I
  | .dwarfDebugLines => DwarfDebugLinesTable I

/-- Schema-indexed equivalence between each named table wrapper and its dependent `Rows` type. -/
def tableRowsEquiv (I : Type) : (s : Schema) → Table I s ≃ Rows I s
  | .dynamicEntries => DynamicEntriesTable.rowsEquiv I
  | .headers => HeadersTable.rowsEquiv I
  | .instructions => InstructionsTable.rowsEquiv I
  | .sections => SectionsTable.rowsEquiv I
  | .strings => StringsTable.rowsEquiv I
  | .symbols => SymbolsTable.rowsEquiv I
  | .relocations => RelocationsTable.rowsEquiv I
  | .versionRequirements => VersionRequirementsTable.rowsEquiv I
  | .versionDefinitions => VersionDefinitionsTable.rowsEquiv I
  | .dwarfDies => DwarfDiesTable.rowsEquiv I
  | .dwarfDiesGraph => DwarfDiesGraphTable.rowsEquiv I
  | .dwarfDebugLines => DwarfDebugLinesTable.rowsEquiv I

end Silmaril.Elf.Sqlelf
