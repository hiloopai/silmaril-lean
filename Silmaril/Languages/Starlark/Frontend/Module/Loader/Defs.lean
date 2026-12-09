module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Modules.Loader.Defs

/-! # UTF-8 entry points for the finite Starlark loader -/

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.Loader

open Modules (Published)

/-- Array position gives the module ID. The caller supplies each entry's label table. -/
structure TextEntry where
  source : ByteArray
  labels : List (String × Modules.Loader.ModuleId) := []

structure Prepared where
  program : Functions.Program := #[]
  manifest : Modules.Loader.Manifest := #[]
  sources : Array ParsedModule := #[]
  /-- Linked declarations contributed by explicitly recursion-enabled entries. -/
  recursiveDeclarations : List Functions.DeclarationId := []

inductive Error where
  | intake (id : Modules.Loader.ModuleId) (error : IntakeError)
  deriving DecidableEq, Repr

/-- Profiles apply by entry index. An unspecified entry has the ordinary
host-free resolution profile, regardless of its importer's profile. -/
def prepareUsing (parseEntry : ByteArray → Except Diagnostic ParsedModule) (sources : Array TextEntry)
    (profiles : Array Functions.Lowering.Resolve.Profile := #[])
    (allowRecursion : Array Bool := #[]) : Except Error Prepared :=
  sources.foldlM (fun prepared entry => do
    let id := prepared.manifest.size
    let parsed ← (parseEntry entry.source).mapError (fun error => .intake id (.frontend error))
    let resolved ← (Modules.Resolve.resolve parsed.toCommands prepared.program (profiles[id]?.getD {})).mapError
      (fun error => .intake id (.validation error))
    let recursiveDeclarations := if allowRecursion[id]?.getD false then
        prepared.recursiveDeclarations ++ List.range' prepared.program.size (resolved.program.size - prepared.program.size)
      else prepared.recursiveDeclarations
    return ⟨resolved.program, prepared.manifest.push ⟨resolved.source, entry.labels⟩,
      prepared.sources.push parsed, recursiveDeclarations⟩) {}

/-- Parse and resolve in input order, appending declarations to one linked table.
The manifest and the spanned source commands have the same array indices. -/
@[expose] def prepareWith (identifiers : IdentifierProfile) (sources : Array TextEntry) : Except Error Prepared :=
  prepareUsing (parseUtf8With identifiers) sources

/-- Prepare a caller-supplied graph with the opt-in postfix grammar on every entry. -/
def prepareWithFields (identifiers : IdentifierProfile) (sources : Array TextEntry) : Except Error Prepared :=
  prepareUsing (parseUtf8WithFields identifiers) sources

/-- Apply one intake profile to every explicitly supplied source in the graph. -/
def prepareWithProfile (profile : FileProfile) (sources : Array TextEntry) : Except Error Prepared :=
  prepareUsing (parseUtf8WithProfile profile) sources

/-- Admit directly quoted defaults in explicitly supplied sources only. -/
def prepareWithQuotedDefaults (profile : FileProfile) (sources : Array TextEntry) : Except Error Prepared :=
  prepareUsing (parseUtf8WithQuotedDefaults profile) sources

/-- A caller supplies each source, its labels, and its own resolve profile. -/
structure ConfiguredEntry where
  text : TextEntry
  resolve : Functions.Lowering.Resolve.Profile := {}

/-- Host capabilities belong to the source being checked, not a load label
or an ambient environment. Exports and labels still use the finite loader. -/
def prepareConfigured (profile : FileProfile) (entries : Array ConfiguredEntry) : Except Error Prepared :=
  prepareUsing (parseUtf8WithQuotedDefaults profile) (entries.map (·.text)) (entries.map (·.resolve))

/-- The same finite link, with list-display defaults admitted at intake. -/
def prepareConfiguredWithListDefaults (profile : FileProfile) (entries : Array ConfiguredEntry) : Except Error Prepared :=
  prepareUsing (parseUtf8WithListDefaults profile) (entries.map (·.text)) (entries.map (·.resolve))

/-- Opt into bare tuple values without changing linking or host resolution. -/
def prepareConfiguredWithBareTupleValues (profile : FileProfile) (entries : Array ConfiguredEntry) : Except Error Prepared :=
  prepareUsing (parseUtf8WithBareTupleValues profile) (entries.map (·.text)) (entries.map (·.resolve))

@[expose] def prepare (sources : Array TextEntry) : Except Error Prepared := prepareWith .legacy sources

/-- Opt into bounded marked user activations; `prepareUsing` supplies the
per-entry policy. Do not reuse a session across different permit limits. -/
@[expose] def Prepared.loadWithRecursion (prepared : Prepared) (limit : Fin 65)
    (id : Modules.Loader.ModuleId) (session : Modules.Loader.Session := {}) : Modules.Loader.Result Published :=
  Modules.Loader.loadWithRecursion prepared.program prepared.manifest ⟨prepared.recursiveDeclarations, limit⟩ id session

/-- Reuse a session with this same prepared graph and linked table. -/
@[expose] def Prepared.load (prepared : Prepared) (id : Modules.Loader.ModuleId)
    (session : Modules.Loader.Session := {}) : Modules.Loader.Result Published :=
  Modules.Loader.load prepared.program prepared.manifest id session

/-- Prepare the supplied bytes and start a cold load. Runtime errors retain the
loader's session, including any dependencies already published. -/
def loadUtf8With (identifiers : IdentifierProfile) (sources : Array TextEntry)
    (id : Modules.Loader.ModuleId) : Except Error (Modules.Loader.Result Published) := do
  let prepared ← prepareWith identifiers sources
  return prepared.load id

@[expose] def loadUtf8 (sources : Array TextEntry) (id : Modules.Loader.ModuleId) :
    Except Error (Modules.Loader.Result Published) := loadUtf8With .legacy sources id

end Silmaril.Languages.Starlark.Frontend.Module.Loader
